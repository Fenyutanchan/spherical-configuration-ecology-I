"""Normalize each M723/M729 support and combine witnesses in a common band.
Usage: python normalize.py input.cpp output.cpp
Run generated verifier with NORM_OUT set for conversion, unset for direct replay.
"""
import sys
from pathlib import Path
s=Path(sys.argv[1]).read_text(encoding='utf8')
def patch(x,y):
    global s
    assert s.count(x)==1,x
    s=s.replace(x,y)
patch('double beta=t.beta/S;\n if(!(beta>1&&beta<30&&pu(beta,a,false)>pu(bound,a-1,true)))return false;', '''double beta;
 double scalar=ldexp(double(t.beta),-44);
 if(!(scalar>0 && scalar<=1 && up(pu(scalar,a,true)*bound)<=1))return false;
 beta=up(1./pu(scalar,a-1,false));''')
patch('assert(verify(t,count,p,ed,a,b,il,ih,L));','''if(convert) {
    Support one{};
    int precision=compress(t,count,p,one,ed,a,b,il,ih,L);
    assert(precision>0);
    t[0]=one;
    hist[p]--;hist[precision]++;raysUsed-=count-1;
    p=precision;count=1;
    Stream s;
    swap(wr,output);
    replay=false;
    byteOut(b);byteOut(p);byteOut(count);t[0].io(s,p,1);s.finish();
    replay=true;
    swap(wr,output);
 }
 assert(count==1&&verify(t,count,p,ed,a,b,il,ih,L));''')
patch('bool readBand(const affine*',Path(__file__).with_name('compress.hpp').read_text(encoding='utf8')+'\nbool readBand(const affine*')
patch('unsigned byteIn(){int v=rd.get();assert(v>=0);return v;}','''const char* file=getenv("NORM_OUT");
bool convert=file!=nullptr;
ofstream output;
bool header=true;
unsigned byteIn(){int v=rd.get();assert(v>=0);if(convert&&header)output.put(char(v));return v;}''')
patch('int end=byteIn()', 'header=false;int end=byteIn()')
patch('if(bands%1000==1)','header=true;if(bands%1000==1)')
patch('int main(int argc,char**argv){','''int main(int argc,char**argv){
 if(convert){assert(argc==6&&string(argv[3])=="verify");output.open(file,ios::binary);assert(output);}''')
patch('cout<<"PASS"', '''if(convert){output.close();assert(output);}
 cout<<"PASS"''')
Path(sys.argv[2]).write_bytes(s.encode('utf8'))
