"""Construct the read-only checker for the shared four-coordinate comparisons."""
from pathlib import Path
import subprocess,sys
subprocess.run([sys.executable,'../adaptive.py','adaptive.cpp','723'],check=True)
subprocess.run([sys.executable,'../compact729/normalize.py','adaptive.cpp','norm.cpp'],check=True)
s=Path('norm.cpp').read_text()
s=s.replace('int compare(Data&','int curr=-1;affine common;Data orig;int route;int compare(Data&')
s=s.replace('affine z0=dc.ht(xc);','affine z0=route?common:dc.ht(xc);')
s=s.replace('if(bands%1000==1)','if(true)')
a=s.index('int test(B');b=s.index(' dc.cube=cube;',a)
s=s[:a]+s[a:b].replace('return 2;','{}').replace('return 3;','{}').replace('return 1;','{}')+''' if(depth==1){orig=dc;return 0;}
 if(route==0)for(int i:{0,1,3,4}){dc.mom[i]=affine{};dc.er[i]=0;}
 dc.cube=false;
'''+s[b+len(' dc.cube=cube;'):]
s=s[:s.index('B iw;')]+r'''
int main(int argc,char** argv){
 assert(argc==3);th=1036./1024;replay=true; mode=Read;
 rd.open(argv[2],ios::binary);assert(rd);
 ifstream grid(argv[1],ios::binary);assert(grid);
 for(int j=lowGrid;j<=69;j++){
   ht_[j]=j==69?1./3:(265+j)/1000.;
   for(int n=5;n<=64;n++)for(int a=5;a<=n;a++){
     U v=0;for(int i=0;i<6;i++){int c=grid.get();assert(c>=0);v|=U(c)<<(8*i);}
     tab[j][a][n]=ldexp(double(v),-44);
     if(a==n)Yroot[j][n]=tab[j][a][n];
   }
 }
 assert(grid.peek()==EOF);
 ifstream roots("root.bin",ios::binary),groups("groupids");assert(roots&&groups);
 int n,idx,hits=0;
 while(groups>>curr>>route>>n){
   B c,r,rad,rr;
   auto pos=rd.tellg();
   proposal=byteIn();assert(proposal<=1);
   for(int j=0;j<n;j++){
      groups>>idx;roots.seekg(112*idx);roots.read((char*)&c,56);roots.read((char*)&r,56);assert(roots);
      if(!j){rad=c;rr=r;for(int l=4;l<7;l++)rad[l]=rr[l]=0;}
      if(!route)continue;
      test(c,r,1);double xc[8]={.5,.5,.5,.5,.5,.5,.5,.5};
      affine L=orig.ht(xc);
      for(int l=4;l<7;l++){L.b+=max(0.,L.v[l]);L.v[l]=0;}
      if(!j)common=L;else{affine D=L;D.acc(common,-1.);common.b+=max(0.,D.maxv())+1e-10;}
   }
   cout<<"group "<<curr<<" "<<pos<<"\n";
   int k=test(rad,rr,0);assert(k>=5);
   hits++;
 }
 assert(hits==6900&&bands==15652&&rd.peek()==EOF&&nLP==0);
 cout<<"PASS "<<hits<<" "<<bands<<endl;
}'''
Path("shared.cpp").write_bytes(s.encode())
