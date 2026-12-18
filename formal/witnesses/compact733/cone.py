"""Generate the reader and optional converter using the previous triangle checker."""
from pathlib import Path
import subprocess,sys
here=Path(__file__).resolve().parent
base=Path(sys.argv[1]).resolve()
subprocess.run([sys.executable,'local.py',str(base)],cwd=here,check=True)
s=(base/'local733.cpp').read_text()
def patch(old,new):
 global s
 assert s.count(old)==1,old
 s=s.replace(old,new)
patch('long long leaf=',(here/'cone.hpp').read_text()+'\nlong long leaf=')
patch(' Q sys[60];',(here/'walk.hpp').read_text()+'\n Q sys[60];')
patch(' X p{};\n     for(double &v:p){',''' X p{};string raw(1,char(bytes));assert(bytes!=7);
     for(double &v:p){''')
patch('assert(hints);\n       if(bytes==8)', '''assert(hints);
       if(convert&&!salvage)raw.append(reinterpret_cast<char*>(&z),bytes);
       if(bytes==8)''')
patch('assert(valid(x,y,p));pairsOK++;',r'''if(convert&&!salvage)data[key(x,y)]=raw;
     if(!convert||logging)assert(valid(x,y,p));
     if(logging){
        for(auto v:{x,y,p})for(double z:v)measure<<z<<" ";
        measure<<floorq<<"\n";
     }
     pairsOK++;''')
patch('if(ab&&bc&&ca)return true;', 'if(ab&&bc&&ca){if(convert)split.push_back(0);return true;}')
patch('if(j==1)return triang(b,c,a,dep,bc,ca,ab);\n  if(j==2)return triang(c,a,b,dep,ca,ab,bc);','''assert(j>=0);
  if(convert)split.push_back(j+1);
  for(int i=0;i<j;i++){X x=a;a=b;b=c;c=x;bool f=ab;ab=bc;bc=ca;ca=f;}''')
patch('bool run(Box o,int dep){','bool run(Box o,int dep,array<int,7> dirs={}){direction=dirs;')
patch('if(j>=4 && o.t[4]', 'bool center=o.t[j]==0; if(j>=4 && o.t[4]')
patch('o.t[j]+=u;return run(o,dep+1);','o.t[j]+=u;dirs[j]=1;return run(o,dep+1,dirs);')
patch('o.t[j]-=u;','o.t[j]-=u;if(center)dirs[j]=-1;')
patch('if(!run(o,dep+1))','if(!run(o,dep+1,dirs))')
patch('o.t[j]+=2*u;return run(o,dep+1);','o.t[j]+=2*u;if(center)dirs[j]=1;return run(o,dep+1,dirs);')
i=s.index('  ++leaf;')
j=s.index('cnt.nok++;',i)
s=s[:i]+r'''  ++leaf;box=o;
  int mode=hints.get();assert(mode==0||mode==1);
  t.salvage=!mode;
  auto previous=pairsOK,saved=kept,n0=discarded;
  if(convert){indexOut<<archive.tellp()<<"\n";archive.put(mode);}
  t.n=good(q,t.sys);assert(t.n>0);
  beginLog(leaf,t.n,t.sys);
  if(!mode){
     auto before=pairsOK;
     auto start=hints.tellg();
     assert(t.check(q));fallback++;
     kept+=pairsOK-before;rows+=t.n*(pairsOK-before);
     if(convert){
        auto length=hints.tellg()-start;hints.seekg(start);
        string buf(length,' ');hints.read(buf.data(),length);assert(hints);archive<<buf;
     }
  }else{
     if(convert)assert(t.check(q));
     t.reduced(q);
  }
  if(convert)stats<<leaf<<" "<<t.n<<" "<<(pairsOK-previous)<<" "<<(kept-saved)<<" "<<(discarded-n0)<<"\n";
  if(logging){measure.close();rejectLog.close();logging=false;}
''' + s[j:]
patch(' prepare(argc,argv);',''' assert((argc==5||argc==6||argc==7)&&string(argv[1])=="--check");
 convert=string(argv[3])=="convert";
 if(convert){
    assert(argc>=6&&string(argv[4])!=argv[5]);archive.open(argv[5],ios::binary);assert(archive);
    stats.open(string(argv[5])+".stats");assert(stats);indexOut.open(string(argv[5])+".idx");assert(indexOut);
    argv[3]=const_cast<char*>("read");
 }else assert(string(argv[3])=="read"&&argc<=6);
 if(argc==(convert?7:6))prefix=argv[argc-1];
 prepare(5,argv);''')
patch('finish();cout',r'''finish();
 if(convert){indexOut<<archive.tellp()<<"\n";stats.close();assert(stats);indexOut.close();archive.close();assert(archive&&indexOut);}
 assert(!nft&&!ncut);
 cout<<"retained "<<kept<<" rows "<<rows<<" triangles "<<triangles<<" excluded "<<discarded<<endl;
 cout''')
(base/'cone733.cpp').write_bytes(s.encode())
