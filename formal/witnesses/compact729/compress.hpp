// One candidate per band, with the reciprocal norm rounded down.
// The reader verifies this candidate without using pow or a root solver.
int compress(Support* in,int n,int p,Support& t,const affine* ed,int a,int b,int il,int ih,const affine& L){
 double d[edges]={},sl=0;
 for(int j=0;j<n;j++){
    double m=in[j].mult;
    for(int i=0;i<edges;i++)d[i]+=m*powi(ldexp(double(in[j].q[i]),-p),a-1);
    sl+=m*in[j].slope;
 }
 double mx=*max_element(d,d+edges);assert(mx>0);
 double q[edges];
 for(int i=0;i<edges;i++)q[i]=n==1?ldexp(double(in[0].q[i]),-p):pow(d[i]/mx,1./(a-1));
 t.mult=1;
 for(int u:{4,6,8,10,12,16,20,24,28,32,36,40,44}){
    if(n==1 && u<p)continue;
    double norm=0;
    for(int i=0;i<edges;i++){
        t.q[i]=llround(ldexp(q[i],u));
        norm+=w[i]*powi(ldexp(double(t.q[i]),-u),a);
    }
    double sigma=pow(norm,-1./a);
    t.beta=U(floor(ldexp(sigma,44)))-2;
    t.slope=llround(sl/mx);
    if(abs(t.slope)>=(I(1)<<48))continue;
    if(verify(&t,1,u,ed,a,b,il,ih,L))return u;
 }
 cerr<<"FAIL "<<bands<<" "<<a<<" "<<b<<" "<<n<<" "<<p<<" "<<mx<<" "<<sl<<endl;
 return 0;
}
