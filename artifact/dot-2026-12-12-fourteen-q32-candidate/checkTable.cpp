// Independent numerical smoke test of exactly the generated little-endian
// table bytes. This is not a theorem and not a dependency of any Lean proof.
#include <bits/stdc++.h>
using namespace std;
using U=unsigned __int128;
using B=vector<uint8_t>;
using Digit=uint16_t;
using Word=uint64_t;
using Tape=array<Digit,16>;
Word which;
void check(bool ok,int line){
  if(!ok) throw runtime_error("check failed at "+to_string(line)+" row "+to_string(which));
}
#define CHECK(x) check(static_cast<bool>(x),__LINE__)
using Path=filesystem::path;
string padded(int i,int n=5){string s=to_string(i);return string(n-s.size(),'0')+s;}
B bytes(const Path&p){
  ifstream f(p,ios::binary); CHECK(f);
  B b(filesystem::file_size(p));CHECK(f.read((char*)b.data(),b.size()).good());return b;
}
B many(const string&prefix){
  B b;
  for(int i=0;;i++){
    Path p="data/"+prefix+padded(i)+".bin";if(!filesystem::exists(p))break;
    auto z=bytes(p);b.insert(b.end(),z.begin(),z.end());
  }
  CHECK(!b.empty());return b;
}
Word get(const B&b,size_t p,int n){
  CHECK(n<=64&&p+n<=b.size()*8);
  U x=0;memcpy(&x,b.data()+p/8,(p%8+n+7)/8);
  return Word(x>>(p%8))&((n==64)?UINT64_MAX:(Word(1)<<n)-1);
}
enum {N,E,S,W};
constexpr int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
void step(int&x,int&y,int&d,int bit){d=(d+(bit?3:1))&3;x+=dx[d];y+=dy[d];}
struct Pattern{
  int e,q,n,h,p,g;
  Tape care{},want{},flips{};
  Pattern(const B&b,int j){
    size_t k=size_t(j)*374;
    auto part=[&](int l){auto v=get(b,k,l);k+=l;return int(v);};
    e=part(4);q=part(4);n=part(9);h=part(4);p=part(4);g=part(4);
    for(int i=0;i<9;i++)care[i]=part(15);
    for(int i=0;i<9;i++)flips[i]=part(15);
    for(int i=0;i<5;i++)want[i]=part(15);
  }
  void verify()const{
    CHECK(q>0&&e>0&&e<=14&&e%2==0);
    Tape a=want,c{},f{};
    int x=e/2,y=x,d=E;
    for(int t=0;t<=n;t++){
       int r=x+y,u=x-y;
       if(h==15&&t==n){CHECK(u==2*p&&r==g&&p<q&&g<=14&&d==E);break;}
       CHECK(t<n);
       if(r<0||r>14||u<0){
          CHECK(t+1==n);if(r<0||r>14){CHECK(!h);}else{CHECK(r==h&&h>0&&h<14&&h%2);}
          break;
       }
       int v=u/2;
       CHECK(v>=0&&v<q&&v<16);int bit=(a[v]>>r)&1;
       a[v]^=1<<r;c[v]|=1<<r;f[v]^=1<<r;
       step(x,y,d,bit);
    }
    CHECK(c==care&&f==flips);
    for(int i=0;i<16;i++)CHECK((want[i]&care[i])==want[i]);
  }
  void fits(const Tape&a,int shot,int price)const{
    CHECK(q<=price&&e==2*((shot+1)/2));
    for(int i=0;i<16;i++)CHECK((a[i]&care[i])==want[i]);
    if(h==15){
      CHECK(p>=1&&p<q&&(g==2||g==4||g==6));
      int shift=g-2;
      auto at=[&](int j){return (a[j]^flips[j])>>shift;};
      CHECK((at(p-1)&0xf8)==0xd8&&(at(p)&0xfe)==0xf2&&(at(p+1)&0x3ff)==0x3b0);
      for(int j=p+2;j<16;j++)CHECK((at(j)&0x7ff)==0);
    }
  }
};
struct Side{
  bool high;
  using Panel=array<Digit,16>;
  using Set=array<Word,64>;
  vector<Set> sets;
  vector<Panel> base,panel;
  vector<Word> move,marks;
  vector<array<Digit,4>> red;
  Side(bool h):high(h){
    string key=h?"High":"Low";
    auto a=many(key+"sets");
    CHECK(a.size()%512==0);sets.resize(a.size()/512);memcpy(sets.data(),a.data(),a.size());
    a=many(key+"reduced");red.resize(a.size()/6);
    CHECK(a.size()==red.size()*6);
    for(unsigned i=0;i<red.size();i++){
       red[i][0]=i;memcpy(&red[i][1],a.data()+i*6,6);
    }
    a=many(key+"basic");base.resize(a.size()/30);CHECK(a.size()==base.size()*30);
    for(unsigned i=0;i<base.size();i++)memcpy(base[i].data(),a.data()+i*30,30);
    a=many(key+"panel");panel.resize(a.size()/32);CHECK(a.size()==panel.size()*32);
    memcpy(panel.data(),a.data(),a.size());
    a=many(key+"move");move.resize(a.size()*8/50);
    for(unsigned i=0;i<move.size();i++)move[i]=get(a,50*i,50);
    a=many(key+"mark");marks.resize(panel.size());
    for(unsigned i=0;i<marks.size();i++)marks[i]=get(a,15*i,15);
  }
  bool has(int sid,int m)const{
    CHECK(m>=0&&m<4096);
    return (sets.at(sid)[m>>6]>>(m&63))&1;
  }
  bool sub(int s,int t)const{
    if(s==t)return true;
    for(int j=0;j<64;j++)if(sets.at(s)[j]&~sets.at(t)[j])return false;
    return true;
  }
  template<class F>void each(int s,F f)const{
    int n=0;
    for(int j=0;j<64;j++){
       for(Word b=sets.at(s)[j];b;b&=b-1){
         int i=64*j+__builtin_ctzll(b);f(i);n++;
       }
    }
    CHECK(n<=128);
  }
  bool inside(int x,int y)const{return x<y&&(high?x>=4:y<=3)&&0<=x+y&&x+y<=14;}
  int addr(int x,int y)const{
    CHECK(inside(x,y));int r=high?7-x:y,c=high?14-x-y:x+y;
    return r*(r-1)+c;
  }
  void walk(const Panel&p,int z,int x,int y,int d)const{
    for(int k=0;k<24;k++){
       if(x+y<0||x+y>14)return;
       if(x==y){
          int j=x+y-((z>>addr(x-1,y))&1);
          CHECK(j>0&&j<=14&&has(p[j],z));return;
       }
       if(!inside(x,y)){CHECK(has(p[0],z));return;}
       int i=addr(x,y);int bit=(z>>i)&1;z^=1<<i;step(x,y,d,bit);
    }
    CHECK(false);
  }
  void verify()const{
    for(unsigned s=0;s<red.size();s++){
      which=s;
      each(s,[&](int m){
         CHECK(has(red[s][1],((m&3)<<2)|((m&60)<<4)));
         CHECK(has(red[s][2],(m&3)<<6));CHECK(has(red[s][3],0));
      });
    }
    for(unsigned i=0;i<base.size();i++){
      which=i;auto&p=base[i];
      for(int j=1;j<=7;j++)if(!inside(j-1,j))CHECK(sub(p[0],p[j*2]));
      each(p[0],[&](int m){
        for(int v=0;v<3;v++)if(high)walk(p,m,4,6+2*v,E);else walk(p,m,2*v-2,3,S);
      });
    }
    for(unsigned i=0;i<panel.size();i++){
      which=i;auto&p=panel[i];auto&q=base.at(p[15]);CHECK(p[0]==q[0]);
      for(int j=1;j<=14;j++){
         CHECK(sub(q[j],p[j]));
         if(!(marks[i]>>j&1))CHECK(none_of(sets[p[j]].begin(),sets[p[j]].end(),[](Word w){return w;}));
      }
    }
    CHECK(has(panel.at(0)[0],0));
    for(unsigned i=0;i<move.size();i++){
      which=i;Word v=move[i];auto&p=panel.at(v>>35);
      int d=v>>32&7,h=v>>28&15,cv=v>>16&4095,x=h/2-d,y=h/2+1+d;
      each(v&65535,[&](int m){
        int z=m|cv;walk(p,z,x,y,N);
        if(!inside(x,y)&&x+1==y)CHECK(h>=1&&h<=14&&has(p[h],z));
      });
    }
    cout<<(high?"upper":"lower")<<" OK: "<<red.size()<<" trims, "<<base.size()<<" bases, "<<panel.size()<<" panels, "<<move.size()<<" moves\n";
  }
  int choose(int s,int h,int d,const Tape&b,int i)const{
    Word w=move.at(i);CHECK((w&65535)==red.at(s)[min(3,d)]);
    CHECK(int(w>>32&7)==d&&int(w>>28&15)==h);
    int clip=0;
    for(int j=1;j<=3;j++)for(int u=0;u<2*j;u++){
       int p=d-j+u/2;
       if(p>=0)clip|=((b[p]>>(high?14-u:u))&1)<<(j*(j-1)+u);
    }
    CHECK(int(w>>16&4095)==clip);
    return w>>35;
  }
};
struct Vertex{
  U value;
  int lane()const{return value&15;}
  int lo()const{return value>>4&65535;}
  int hi()const{return value>>20&65535;}
  int price()const{return value>>36&63;}
  U tape()const{return value>>42;}
};
int main(){
  CHECK(endian::native==endian::little);
  auto src=bytes("FourteenGraphData.lean");string body(src.begin(),src.end());
  string before="header, fun _ => 0, ";
  size_t p=body.find(before);CHECK(p!=string::npos);
  auto n=stoul(body.substr(p+before.size()));
  string start=body.substr(body.find("0x",p)+2);
  start=start.substr(0,start.find_first_not_of("0123456789abcdef"));
  if(start.size()%2)start="0"+start;
  B initial;
  while(start.size()){
    initial.push_back(stoul(start.substr(start.size()-2),nullptr,16));
    start.resize(start.size()-2);
  }
  initial.resize(50,0);
  Side low(false),high(true);
  low.verify();high.verify();
  auto pb=many("patterns");vector<Pattern> patterns;
  for(unsigned i=0;i<pb.size()*8/374;i++){
    which=i;patterns.emplace_back(pb,i);patterns.back().verify();
  }
  cout<<"pattern OK: "<<patterns.size()<<"\n";
  B heads(n*15);
  for(size_t i=0;i<n;i+=2048){
     auto x=bytes("data/head"+padded(i/2048)+".bin");
     CHECK(x.size()==15*min(n-i,size_t(2048)));memcpy(heads.data()+15*i,x.data(),x.size());
  }
  auto vertex=[&](unsigned i)->Vertex{
     CHECK(i<n);U z=0;memcpy(&z,heads.data()+15*i,15);return Vertex{z};
  };
  Word active=0,wall=0,seed=0;
  auto child=[&](const B&bin,size_t offset,int l,int r,int flags,U b,int q){
    CHECK(q>0);Word bits=low.marks.at(l)&high.marks.at(r)&flags;
    while(bits){
       int f=63-__builtin_clzll(bits);bits^=Word(1)<<f;
       int tag=get(bin,offset,26);offset+=26;
       if(tag<(1<<25)){
          auto t=vertex(tag);
          CHECK(t.lane()==f&&t.tape()==b&&t.price()<=q);
          CHECK(low.sub(low.panel[l][f],t.lo())&&high.sub(high.panel[r][f],t.hi()));
          active++;
       }else{
          auto&pat=patterns.at(tag-(1<<25));CHECK(pat.h==0||pat.h==15);
          Tape tape{};for(int i=0;i<5;i++)tape[i]=(b>>(15*i))&32767;
          pat.fits(tape,f,q);
          if(!pat.h)wall++;else seed++;
       }
    }
  };
  child(initial,0,0,0,0x5554,0,32);
  size_t k=0;
  for(int group=0;k<n;group++){
     auto file=many("details"+padded(group,4));size_t size=min(n-k,group?size_t(32768):size_t(4096));
     CHECK(file.size()==(237*size+7)/8);
     for(size_t j=0;j<size;j++,k++){
        which=k;auto v=vertex(k);auto row=get(file,j*237,55);auto&pat=patterns.at(row&0xfffff);
        int h=pat.h,d=row>>52;
        CHECK(h>=1&&h<=13&&d<v.price());
        Tape b{};for(int i=0;i<5;i++)b[i]=v.tape()>>(15*i)&32767;
        pat.fits(b,v.lane(),v.price());for(int i=0;i<16;i++)b[i]^=pat.flips[i];
        int l=low.choose(v.lo(),h,d,b,row>>20&65535);
        int r=high.choose(v.hi(),h,d,b,row>>36&65535);
        for(int t=d+5;t<16;t++)CHECK(!b[t]);
        U a=0;for(int i=0;i<5;i++)a|=U(b[d+i])<<(15*i);
        int f=(d||v.lane()==h)?0x5554:v.lane()==h+1?(1<<h):(0x5554|(1<<h));
        child(file,237*j+55,l,r,f,a,v.price()-d);
     }
     if(group%30==0)cerr<<"verified "<<k<<" sec="<<double(clock())/CLOCKS_PER_SEC<<"\n";
  }
  cout<<"preflight OK: "<<k<<" rows; "<<active<<" active; "<<wall<<" walls; "<<seed<<" seeds (including the root); q=32\n";
}

