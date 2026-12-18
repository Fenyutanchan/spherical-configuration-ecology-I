#include <cstdint>
#include <cstdio>
using U=uint64_t;
using I=int64_t;
using Wide=__int128;
constexpr double S=1099511627776.; // 2^40
bool replay=false;
ifstream rd;ofstream wr;
int bands=0,raysUsed=0,hist[45]={};
double minGap=1e9;
void byteOut(U v){wr.put(char(v&255));}
unsigned byteIn(){int v=rd.get();assert(v>=0);return v;}
int peekEnd(){return rd.peek();}
struct Stream{
 U buf=0;int n=0;
 U field(U x,int bits){
    U mask=(U(1)<<bits)-1;
    if(replay){
        while(n<bits){buf|=U(byteIn())<<n;n+=8;}
        x=buf&mask;buf>>=bits;n-=bits;
    }else{
        assert(x<=mask);buf|=x<<n;n+=bits;
        while(n>=8){byteOut(buf);buf>>=8;n-=8;}
    }
    return x;
 }
 void finish(){if(replay)assert(!buf);else if(n)byteOut(buf);}
};
struct Support{
 U q[edges],mult,beta;
 I slope;
 I coeff[9];
 void io(Stream& s,int p,int count){
    mult=count==1?1:s.field(mult,p+1);assert(mult>0&&mult<=(U(1)<<p));
    beta=s.field(beta,45);
    slope=I(s.field(U(slope+(I(1)<<48)),49))-(I(1)<<48);
    for(U& v:q){
        U flag=s.field(v==0?0:v==(U(1)<<p)?1:2,2);
        assert(flag<3);
        v=flag==0?0:flag==1?(U(1)<<p):s.field(v,p);
    }
 }
};
// Upper and lower floating bounds for the root inequality, no root search on replay.
double up(double x){return nextafter(x,INFINITY);}
double pu(double x,int n,bool upper){
 double y=1;
 auto mul=[&](double u,double v){return nextafter(u*v,upper?INFINITY:0.);};
 while(n){if(n&1)y=mul(y,x);n>>=1;if(n)x=mul(x,x);}
 return y;
}
bool derive(Support& t,int p,const affine* ed,int a,int b,int il,int ih,const affine& L){
 double sum=0,ld=0,bound=0;affine cut{};
 for(int i=0;i<edges;i++){
    double v=double(t.q[i])/(U(1)<<p);
    double y=powi(v,a-1)*w[i];sum+=y;ld+=y*v;cut.acc(ed[i],y);
    bound=up(bound+pu(v,a,true)*w[i]);
 }
 if(!replay)t.beta=U(ceil((pow(ld,1.-1./a)+1.e-10)*S));
 double beta=t.beta/S;
 if(!(beta>1&&beta<30&&pu(beta,a,false)>pu(bound,a-1,true)))return false;
 double l=ht_[il],h=ht_[ih],k=b?double(a)/b:0.;
 double lo=beta*Yroot[il][a]-sum,hi=beta*Yroot[ih][a]-sum;
 double lo1=a==b?lo:beta*k*tab[il][a][b]+sum*(l-k*(1+l));
 double hi1=a==b?hi:beta*k*tab[ih][a][b]+sum*(h-k*(1+h));
 if(il==ih){cut.b-=lo;cut.v[7]=lo-lo1;}
 else{
    double slope=t.slope/S;
    assert(abs(slope)<240);
    double c=max(-slope,0.)*max(0.,L.maxv()-h+1.e-10);
    if(il==lowGrid&&slope>0)l=min(l,L.minv()-1.e-9);
    double al=max(lo-slope*l,hi-slope*h),ah=max(lo1-slope*l,hi1-slope*h);
    cut.b-=al+c;cut.v[7]=al-ah;cut.acc(L,-slope);
 }
 cut.b-=1.e-8;
 for(int i=0;i<=8;i++){
    double x=i?cut.v[i-1]:cut.b;assert(abs(x)<8192);
    t.coeff[i]=I(floor(x*S));
 }
 return true;
}
bool verify(Support* t,int count,int p,const affine* ed,int a,int b,int il,int ih,const affine& L){
 Wide c[9]={};U mass=0;
 for(int i=0;i<count;i++){
    if(!derive(t[i],p,ed,a,b,il,ih,L))return false;
    mass+=t[i].mult;
    for(int j=0;j<9;j++)c[j]+=Wide(t[i].mult)*t[i].coeff[j];
 }
 Wide gap=c[0];for(int j=1;j<9;j++)if(c[j]<0)gap+=c[j];
 if(gap<=Wide(mass)*1024)return false;
 minGap=min(minGap,double(gap)/mass/S);
 return true;
}
void record(Support* t,int count,int p,int a,int b){
 hist[p]++;bands++;raysUsed+=count;
 Stream s;
 for(int i=0;i<count;i++)t[i].io(s,p,count);
 s.finish();
}
void saveBand(LP& z,const affine* ed,int a,int b,int il,int ih,const affine& L){
 double mx=0;for(auto [i,w]:z.keep)mx=max(mx,w);
 assert(z.keep.size()<=9&&mx>0);
 for(int p:{4,6,8,10,12,16,20,24,32,40,44}){
    Support t[9]={};int count=0;
    for(auto [i,w]:z.keep){
        U mult=llround(w/mx*(U(1)<<p));if(!mult)continue;
        auto& r=z.rays[i];auto& u=t[count++];
        u.mult=mult;u.slope=llround(r.slope*S);
        for(int j=0;j<edges;j++)u.q[j]=llround(r.t[j]*(U(1)<<p));
    }
    if(count==1)t[0].mult=1;
    if(verify(t,count,p,ed,a,b,il,ih,L)){
        byteOut(b);byteOut(p);byteOut(count);record(t,count,p,a,b);return;
    }
 }
 cerr<<"unresolved "<<bands<<" "<<a<<" "<<b<<endl;abort();
}
bool readBand(const affine* ed,int a,int b,int il,int ih,const affine& L){
 int end=byteIn(),p=byteIn(),count=byteIn();
 assert(end==b&&p>=4&&p<=44&&count>0&&count<=9);
 Support t[9]={};record(t,count,p,a,b);
 assert(verify(t,count,p,ed,a,b,il,ih,L));
 if(bands%1000==1){
   cout<<"sample "<<bands<<" "<<a<<" "<<p<<" "<<count;
   for(int i=0;i<count;i++){
     cout<<" "<<t[i].mult<<" "<<t[i].beta;
     for(auto v:t[i].q)cout<<" "<<v;
     for(auto v:t[i].coeff)cout<<" "<<v;
   }
   cout<<"\n";
 }
 return true;
}
