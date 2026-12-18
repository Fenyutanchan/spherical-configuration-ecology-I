"""Generate a single translation unit from the paper's unmodified checker."""
from pathlib import Path
import sys
src=Path(__file__).resolve().parents[2]/'论文全文/cert/mirror'
s=(src/'comparison.hpp').read_text(encoding='utf8')
def patch(old,new):
    global s
    assert s.count(old)==1,old
    s=s.replace(old,new)

patch('struct LP{','''struct Ray { double t[edges], slope; };
struct LP{
 Ray rays[128];
 vector<pair<int,double>> keep;''')
patch('if(e>1e-8)return -1;', 'if(e>1e-8){keep.emplace_back(n,1.);return -1;}')
patch('if(basic[k]>=2*N)comb.acc', 'if(basic[k]>=2*N)keep.emplace_back(basic[k]-N,1.);\n           if(basic[k]>=2*N)comb.acc')
patch('scale+=mult;', 'keep.emplace_back(cols[i]-N,mult);scale+=mult;')
patch('LP z;z.init();nLP++;','''if(replay) return readBand(ed,a,b,il,ih,L);
    LP z;z.init();nLP++;''')
patch('double sum=0,ld=0;affine cut{};', '''Ray& ray=z.rays[z.n];ray.slope=0;
       for(int i=0;i<edges;i++)ray.t[i]=max(0.,t[i])/T;
       double sum=0,ld=0;affine cut{};''')
patch('cut.acc(L,-slope);','ray.slope=slope;cut.acc(L,-slope);')
patch('if(u)return u<0;', 'if(u<0)saveBand(z,ed,a,b,il,ih,L);if(u)return u<0;')
patch('if((mode!=Read||!(hints[policy]&cut)) && band(a,b,jl,jh,z0))return true;', '''if(replay){
      if(peekEnd()==b)return band(a,b,jl,jh,z0);
   }else if((mode!=Read||!(hints[policy]&cut)) && band(a,b,jl,jh,z0))return true;''')
patch('assert(j1>=j0);','''assert(j1>=j0);
 if(replay){int l=byteIn(),h=byteIn();assert(l==j0&&h==j1);}
 else {byteOut(j0);byteOut(j1);}''')
patch('norm=sqrt(norm)*(1.+1.e-10);','if(!replay)norm=sqrt(norm)*(1.+1.e-10); Wide norm2=0;')
patch('double v=ps[i]/norm;', '''U raw=0;
       if(replay){for(int j=0;j<6;j++)raw|=U(byteIn())<<(8*j);}
       else{raw=U(llround(ldexp(ps[i]/norm,46))+(I(1)<<46));
            for(int j=0;j<6;j++)byteOut(raw>>(8*j));}
       I num=I(raw)-(I(1)<<46);norm2+=Wide(num)*num;
       double v=ldexp(double(num),-46);''')
patch('assert(sum<1.-1.e-11);','assert(norm2<=(Wide(1)<<92)&&sum<1.-1.e-11);')
patch('struct Data{',Path('witness.hpp').read_text()+'\nstruct Data{')
task=sys.argv[2] if len(sys.argv)>2 else '723'
if task=='730':
    s=(src/'regions/cover.cpp').read_text().replace('#include "../comparison.hpp"',s)
else:
    assert task in ('723','729')
    s=(src/'angular.hpp').read_text().replace('#include "comparison.hpp"',s)
    s=(src/('four/global.cpp' if task=='723' else 'angles/narrow.cpp')).read_text().replace('#include "../angular.hpp"',s)
s=s.replace('#pragma omp parallel for schedule(dynamic,1) num_threads(3)','')
patch('if(argc==3&&string(argv[1])=="--emit"){','''assert(argc==5||argc==6);
 replay=string(argv[3])=="verify";assert(replay||string(argv[3])=="export");
 if(replay){rd.open(argv[4],ios::binary);assert(rd);}
 else{wr.open(argv[4],ios::binary);assert(wr);}
 assert(string(argv[1])=="--check");
 if(argc==3&&string(argv[1])=="--emit"){''')
patch('else if(argc==3&&string(argv[1])=="--check")','else if(argc>=5&&string(argv[1])=="--check")')
patch(' pre();',''' if(!replay)pre();
 else{
   assert(argc==6);
   ifstream grid(argv[5],ios::binary);assert(grid);
   for(int j=lowGrid;j<=69;j++){
     ht_[j]=j==69?1./3:(265+j)/1000.;
     for(int n=5;n<=64;n++)for(int a=5;a<=n;a++){
       U v=0;for(int i=0;i<6;i++){int c=grid.get();assert(c>=0);v|=U(c)<<(8*i);}
       tab[j][a][n]=ldexp(double(v),-44);
       if(a==n)Yroot[j][n]=tab[j][a][n];
     }
   }
   assert(grid.peek()==EOF);
 }''')
patch('cout<<"PASS"', '''if(replay){assert(rd.peek()==EOF&&nLP==0&&nIt==0);}
 else{wr.close();assert(wr);}
 cout<<"bands "<<bands<<" rays "<<raysUsed<<" LP "<<nLP<<" minGap "<<minGap<<endl;
 for(int i=0;i<=44;i++)if(hist[i])cout<<i<<" bits "<<hist[i]<<endl;
 cout<<"PASS"''')
Path(sys.argv[1]).write_text(s,encoding='utf8')
