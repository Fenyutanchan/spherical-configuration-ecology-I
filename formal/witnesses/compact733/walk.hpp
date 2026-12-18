 // Conversion follows the previous subdivision, never optimizing a velocity again.
 vector<int> split;
 size_t pos=0;
 map<K,string> data;
 set<K> sent;
 void skipTree(){
    if(split.at(pos++)){skipTree();skipTree();}
 }
 void use(X x,X y){
    auto id=key(x,y);
    if(!sent.insert(id).second)return;
    if(convert){
       if(x==y){
          double a=alpha.at(id.first);
          int j=0;while(a!=0&&a!=ldexp(1.,-j)){++j;assert(j<=8);}
          archive.put(j);
       }
       archive<<data.at(id);
    }else assert(pair(x,y));
    kept++;rows+=n;
 }
 void walk(Cone &cone,X a,X b,X c,int dep){
    int op;
    if(convert){
       int p=cone.exclude(a,b,c,1,-1);
       int m=p<0?-1:cone.exclude(a,b,c,-1,-1);
       if(m>=0){
          archive.put(4);archive.put(p);archive.put(m);skipTree();discarded++;return;
       }
       op=split.at(pos++);archive.put(op);
    }else{
       op=hints.get();assert(op>=0&&op<=4);
       if(op==4){
          cone.exclude(a,b,c,1,hints.get());cone.exclude(a,b,c,-1,hints.get());
          discarded++;return;
       }
    }
    if(!op){
       triangles++;
       use(a,a);use(b,b);use(c,c);use(a,b);use(b,c);use(c,a);return;
    }
    assert(dep>0);
    for(int i=1;i<op;i++){X x=a;a=b;b=c;c=x;}
    X d=.5*(a+b);
    walk(cone,d,a,c,dep-1);walk(cone,d,b,c,dep-1);
 }
 void reduced(Geo const&o){
    Cone cone(o);
    for(double j:{1.,-1.})for(double l:{-1.,1.})
       walk(cone,{1,0,0},{0,j,0},{0,0,l},depth);
    if(convert)assert(pos==split.size());
 }
