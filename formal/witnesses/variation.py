from pathlib import Path
import sys,re
base=Path('../../论文全文/cert/mirror')
k=sys.argv[1]
main={'732':'stationary/check.cpp','733':'regions/force.cpp'}[k]
s=(base/'stationary/variation.hpp').read_text()
s=s.replace('bool replay=false;', '''bool replay=false;
ifstream hints;ofstream emit;
long long pairsOK=0,splitOnly=0;''').replace('assert(argc==1||argc==3);','''assert(argc==5);
 if(string(argv[3])=="read"){hints.open(argv[4],ios::binary);assert(hints);}
 else{assert(string(argv[3])=="write");emit.open(argv[4],ios::binary);assert(emit);}''')
s=s.replace('void finish(){','''void finish(){
 if(hints.is_open())assert(hints.peek()==EOF);
 else{emit.close();assert(emit);}
 cout<<"supports "<<pairsOK<<" split flags "<<splitOnly<<endl;''')
s=s.replace(' bool pair(X x,X y) {', ''' X found;
 bool pair(X x,X y){
   if(hints.is_open()){
     int bytes=hints.get();assert(bytes>=0&&bytes<=8);
     if(!bytes){splitOnly++;return false;}
     X p{};
     for(double &v:p){
       long long z=0;hints.read(reinterpret_cast<char*>(&z),bytes);assert(hints);
       if(bytes==8){static_assert(sizeof(v)==8);__builtin_memcpy(&v,&z,8);}
       else v=ldexp(double(z)-(1LL<<(bytes*8-1)),6-8*bytes);
     }
     assert(valid(x,y,p));pairsOK++;return true;
   }
   if(!search(x,y)){emit.put(0);splitOnly++;return false;}
   for(int m=1;m<=6;m++){
     X p=found;
     for(double &v:p)v=ldexp(round(ldexp(v,8*m-6)),6-8*m);
     if(!valid(x,y,p))continue;
     emit.put(m);
     for(double v:p){long long z=llround(ldexp(v,8*m-6))+(1LL<<(8*m-1));emit.write((char*)&z,m);}
     pairsOK++;return true;
   }
   assert(valid(x,y,found));emit.put(8);
   for(double v:found)emit.write((char*)&v,8);
   pairsOK++;return true;
 }
 bool valid(X x,X y,X p){
   for(double t:p)if(!(abs(t)<20))return false;
   double z[6]={x[0]*y[0],x[0]*y[1]+x[1]*y[0],x[1]*y[1],x[0]*y[2]+x[2]*y[0],x[1]*y[2]+x[2]*y[1],x[2]*y[2]};
   for(int j=0;j<n;j++){
     F t;
     for(int i=0;i<6;i++)if(z[i])t=t+z[i]*sys[j][i];
     for(int i=0;i<3;i++)t=t+p[i]*sys[j][6+i];
     if(!(t.lo()>=1e-8))return false;
   }
   return true;
 }
 bool search(X x,X y){''').replace('if(bad==-1)return','if(bad==-1)found=p; if(bad==-1)return')
s=s.replace('if(!triang(a,u,v,depth,pair(a,u),pair(u,v),pair(v,a)))','bool au=pair(a,u),uv=pair(u,v),va=pair(v,a); if(!triang(a,u,v,depth,au,uv,va))')
t=re.sub(r'#include ".*variation.hpp"',lambda _:s,(base/main).read_text())
Path(sys.argv[2]).write_text(re.sub(r'#pragma omp.*|#include <omp.h>','',t))
