from pathlib import Path
import subprocess,sys
base=Path(sys.argv[1]).resolve()
base.mkdir(exist_ok=True, parents=True)
subprocess.run([sys.executable,'variation.py','733',str(base/'v733_template.cpp')],cwd='..',check=True)
s=(base/'v733_template.cpp').read_text()
s=s.replace('t.lo()>=1e-8','t.lo()>=floorq+1e-8').replace('worst=1e-8','worst=floorq+1e-8').replace('basis[bad],1)-2e-6','basis[bad],1)-floorq-2e-6')
s=s.replace('struct Test{', r'''
#include <map>
#include <sstream>
long long leaf=0,vertices=0,hits=0,fallback=0;
struct Test{
 map<X,double> alpha;
 map<pair<X,X>,bool> memo;
 bool salvage=false;
 double floorq=0;
 ostringstream output;
 bool choose(X x,X y){
  if(hints.is_open()){
    int code=hints.get(); assert(code>=0&&code<=8);
    alpha[x]=code?ldexp(1.,-code):0;
    floorq=alpha[x]*alpha[x]; return record(x,y);
  }
  for(int j=1;j<=8;j++){
    alpha[x]=ldexp(1.,-j);floorq=alpha[x]*alpha[x];
    if(search(x,y)){output.put(j);return record(x,y);}
  }
  alpha[x]=0;floorq=0;output.put(0);return record(x,y);
 }
 bool pair(X x,X y){
   if(salvage)return record(x,y);
   if(y<x)swap(x,y); if(x==y && x<X{})x=y=(-1.)*x;
   auto id=make_pair(x,y);
   if(memo.count(id)){hits++;return memo[id];}
   if(x==y){vertices++;return memo[id]=choose(x,y);}
   floorq=-.5*alpha.at(x<X{}?(-1.)*x:x)*alpha.at(y<X{}?(-1.)*y:y);
   return memo[id]=record(x,y);
 }
''').replace(' bool pair(X x,X y){\n   if(hints',' bool record(X x,X y){\n   if(hints')
s=s.replace('emit.put(','output.put(').replace('emit.write(','output.write(')
s=s.replace('if(try_leaf()&&t.check(q)){', '''if(try_leaf()){
  ++leaf;{
   if(hints.is_open()){
     int mode=hints.get();assert(mode==0||mode==1);t.salvage=!mode;
     assert(t.check(q)); if(!mode)fallback++;
   }else{
     auto a=pairsOK,b=splitOnly;
     if(t.check(q)){emit.put(1);emit<<t.output.str();}
     else{
       pairsOK=a;splitOnly=b;fallback++;
       Test u{};u.depth=13;u.salvage=true;assert(u.check(q));emit.put(0);emit<<u.output.str();
     }
   }
  }
''')
s=s.replace('finish();','finish();cout<<"leaves "<<leaf<<" vertices "<<vertices<<" repeats "<<hits<<" fallback "<<fallback<<endl;')
# Export the same coefficients for paired kernel timings.
def log(text,limit):
 text=text.replace('struct Test{', 'ofstream logq;int remaining=0;\nstruct Test{')
 text=text.replace('assert(valid(x,y,p));', 'assert(valid(x,y,p));if(logq.is_open()){for(auto w:{x,y,p})for(double z:w)logq<<z<<" ";logq<<'+limit+'<<"\\n";}')
 text=text.replace('n=good(o,sys);', 'if(logq.is_open()&&!--remaining){logq.close();exit(0);}n=good(o,sys);if(logq.is_open()){logq<<"Q "<<n<<"\\n";for(int i=0;i<n;i++)for(auto z:sys[i].t){logq<<z.v<<" "<<z.r<<" ";for(double a:z.g)logq<<a<<" ";logq<<"\\n";}}')
 return text.replace('int main(int argc,char**argv){','int main(int argc,char**argv){assert(argc==6);remaining=2;logq.open(argv[5]);assert(logq);logq.precision(17);--argc;')
(base/'local733.cpp').write_text(s)
(base/'sample733.cpp').write_text(log(s,'floorq'))
(base/'old733.cpp').write_text(log((base/'v733_template.cpp').read_text(),'0'))
