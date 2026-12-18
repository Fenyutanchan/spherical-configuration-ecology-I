// Integer exclusion certificates for homogeneous directions in M733.
#include <set>
using K=pair<X,X>;
K key(X x,X y){
 if(y<x)swap(x,y);
 if(x==y && x<X{})x=y=(-1.)*x;
 return {x,y};
}
long long triangles=0,discarded=0,kept=0,rows=0;
bool convert=false,logging=false;
ofstream stats,archive,indexOut,measure,rejectLog;
string prefix;
Box box;
array<int,7> direction;
struct Cone{
 double lo[4],hi[4],bl,bh,ml,mh;
 Cone(Geo const&o){
   bl=o.b.lo();bh=o.b.hi();ml=o.m.lo();mh=o.m.hi();
   for(int i=0;i<4;i++){
    if(i==2){lo[i]=-.03;hi[i]=.03;continue;}
    int j=i==3?6:i+4;
    lo[i]=box.t[j]-box.r[j];hi[i]=box.t[j]+box.r[j];
   }
 }
 int exclude(X a,X b,X c,int sign,int code){
     using Z=long long;
     constexpr Z S=1LL<<32,T=1LL<<14;
     Z rhs[8][3],A[8];
     for(int i=0;i<4;i++){
       int j=i==3?6:i==2?0:i+4;
       A[i]=i!=2&&direction[j]==1?max(0LL,Z(floor(lo[i]*S))-1):Z(floor(lo[i]*S))-1;
       A[i+4]=i!=2&&direction[j]==-1?max(0LL,Z(floor(-hi[i]*S))-1):Z(floor(-hi[i]*S))-1;
     }
     int m=0;
     for(auto t:{a,b,c}){
       Z v[3];for(int i=0;i<3;i++){
         v[i]=llround(sign*T*t[i]);assert(double(v[i])==sign*T*t[i]);
         rhs[i][m]=S*v[i];rhs[i+4][m]=-S*v[i];
       }
       for(int j:{1,-1}){
         Z d=j*v[2],k=j*v[1];
         rhs[j==1?3:7][m]=(d>=0?Z(ceil(bh*S))+1:Z(floor(bl*S))-1)*d+
                 (k>=0?Z(ceil(mh*S))+1:Z(floor(ml*S))-1)*k;
       }
       m++;
     }

     // code -1 selects a witness during conversion. Replay checks one specified row or pair.
     auto valid=[&](int u){
       if(u<0||u>=72)return false;
       int i=u/9,j=u%9;
       if(A[i]<0)return false;
       if(j==8){
          for(int l=0;l<3;l++)if(rhs[i][l]>=0)return false;
       }else{
          if(A[i]<=0||A[j]>=0)return false;
          for(int l=0;l<3;l++)if((__int128)A[i]*rhs[j][l] >= (__int128)A[j]*rhs[i][l])return false;
       }
       if(logging&&!convert){
          rejectLog<<A[i]<<" "<<(j==8?0:A[j]);
          for(int l=0;l<3;l++)rejectLog<<" "<<rhs[i][l]<<" "<<(j==8?0:rhs[j][l]);
          rejectLog<<"\n";
       }
       return true;
     };
     if(!convert){assert(valid(code));return code;}
     for(int i=0;i<8;i++)if(valid(i*9+8))return i*9+8;
     for(int i=0;i<72;i++)if(valid(i))return i;
     return -1;
 }
};

void beginLog(long long id,int n,Q *sys){
 logging=!prefix.empty()&&(id==1||id==37||id==73||id==12522||id==24971||id==37418||id==3807||id==11277||id==18746||id==26216||id==33685);
 if(!logging)return;
 string f=prefix+to_string(id);
 measure.open(f+".log");assert(measure);measure.precision(17);
 rejectLog.open(f+".cuts");assert(rejectLog);
 measure<<"Q "<<n<<"\n";
 for(int i=0;i<n;i++)for(auto z:sys[i].t){
    measure<<z.v<<" "<<z.r<<" ";for(double a:z.g)measure<<a<<" ";measure<<"\n";
 }
}
