// Trains of single 44/76 joints on both walls of a concave corner. Local model as in ../single_joint/local.py, rewritten.
// Tree search: a further joint is only added where the ant came in the dying lap before its highway began; elsewhere it changes nothing.
// Usage: train CORNERS DEPTH THREADS MAXNODES_PER_CORNER [one: "k i:x,p;... o:y,p;..."]   CORNERS: lines NAME WORD1 [WORD2]
use std::{collections::{HashSet,VecDeque,BTreeMap},env,fs,sync::{Mutex,atomic::{AtomicUsize,Ordering::*}}};
const VS:&str="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
const J:[&str;2]=["RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR","RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"];
const S:i32=2700; const O:i32=800; const DX:[i32;4]=[0,1,0,-1]; const DY:[i32;4]=[1,0,-1,0];
fn b(s:&str)->Vec<u8>{s.bytes().map(|c|(c==b'L') as u8).collect()}
fn at(x:i32,y:i32)->usize{((y+O)*S+x+O) as usize}
struct K{v:Vec<u8>,j:[Vec<u8>;2]}
#[derive(Clone,PartialEq,Eq,Hash,Debug)] struct T{i:Vec<(i32,i32)>,o:Vec<(i32,i32)>} // nearest to the corner first: (place of the 44 start, parity)
struct W{seen:Vec<u8>,old:Vec<(u32,u8)>,x0:i32,y1:i32,fl:Vec<(i32,i32)>,fm:i32,rx:i32,ry:i32,g:Vec<u8>,ini:Vec<u8>,now:Vec<u8>,log:Vec<u32>,w:Vec<u8>,p:Vec<(i16,i16)>}
#[derive(Debug)] enum R{Bad,Phase,High{lap:i32,rx:i32,ry:i32},Alive,Lost(i32,&'static str)}
const G:i32=5; const KP:i32=9;
fn disp(w:&[u8])->(i32,i32,usize){let(mut x,mut y,mut h)=(0,0,0);for c in w{h=(h+if *c==1{3}else{1})&3;x+=DX[h];y+=DY[h]}(x,y,h)}
impl W{
 fn new()->W{let n=(S*S) as usize;W{seen:vec![0;n],old:vec![],x0:0,y1:0,fl:vec![],fm:-1,rx:-999,ry:-999,g:vec![0;n],ini:vec![2;n],now:vec![2;n],log:vec![],w:vec![],p:vec![]}}
 fn clear(&mut self){for i in self.log.drain(..){let i=i as usize;self.g[i]=0;self.ini[i]=2;self.now[i]=2}}
 // word of lap m while the corner is intact; None if the phases do not fit
 fn word(k:&K,c:&[Vec<u8>],ph:i32,t:&T,m:i32,x0:i32,y1:i32)->Option<Vec<u8>>{ let mut w=vec![]; let mut x=x0;
  for &(xj,p) in t.i.iter().rev(){let q=(m+p)&1;let a=xj+2*q;if (x-a)&3!=0||x<a{return None} for _ in 0..(x-a)/4{w.extend(&k.v)} w.extend(&k.j[q as usize]);x=a-6}
  let a=2*m; if (x-a)&3!=0||x<a{return None} for _ in 0..(x-a)/4{w.extend(&k.v)} let core=&c[((m+ph) as usize)%c.len()]; w.extend(core); let mut y=2*m+disp(core).1;
  for &(yj,p) in &t.o{let q=(m+p)&1;let b=yj-2*q;if (b-y)&3!=0||b<y{return None} for _ in 0..(b-y)/4{w.extend(&k.v)} w.extend(&k.j[q as usize]);y=b+6}
  if y<y1{for _ in 0..(y1-y)/4+1{w.extend(&k.v)}} Some(w)}
 fn go(&mut self,k:&K,c:&[Vec<u8>],ph:i32,t:&T,laps:i32,mut show:Option<&mut Vec<Vec<usize>>>)->R{ self.clear();
  let ex=t.i.last().map_or(0,|z|z.0); let ey=t.o.last().map_or(0,|z|z.0); let xs=((8*laps+ex+60)/4)*4+if t.i.len()&1==1{2}else{0}; let ys=8*laps+ey+80;
  if xs>S-O-40||ys>S-O-40{return R::Lost(0,"size")}
  for m in 0..KP{ let w=match Self::word(k,c,ph,t,m,xs-6*m,ys-6*m+60){Some(w)=>w,None=>return R::Phase}; let(mut x,mut y,mut h)=(xs-6*m,2*m,0usize);
   for &z in &w{let i=at(x,y); if self.now[i]==2{self.ini[i]=z;self.log.push(i as u32)}else if self.now[i]!=z{return R::Bad} self.now[i]=z^1; h=(h+if z==1{3}else{1})&3;x+=DX[h];y+=DY[h]} }
  for q in 0..self.log.len(){let i=self.log[q] as usize;self.g[i]=self.ini[i]} self.rx=-999;self.ry=-999;
  for m in 0..laps{ if m==self.fm{for q in 0..self.fl.len(){let i=at(self.fl[q].0,self.fl[q].1);self.g[i]^=1;self.log.push(i as u32)}} let(mut x,mut y,mut h)=(xs-6*m,2*m,0usize); let stop=ys-6*m; self.w.clear();self.p.clear(); let mut n=0usize;
   while y<stop{ let i=at(x,y); let c=if n<96{k.v[n&31]}else{self.g[i]}; if self.g[i]!=c^1||true{self.log.push(i as u32)} self.g[i]=c^1; self.w.push(c); self.p.push((x as i16,y as i16)); h=(h+if c==1{3}else{1})&3;x+=DX[h];y+=DY[h]; n+=1;
    if x < -O+30||y < -O+30||x>S-O-30||y>S-O-30{ let w=&self.w; if n>1400&&w[n-1204..n-104]==w[n-1100..]{return self.high(k,t,m)} return R::Lost(m,"edge")}
    if n%1000==0{ let w=&self.w; if n>6000&&w[n-1204..n-104]==w[n-1100..]{return self.high(k,t,m)} if n>400000{return R::Lost(m,"steps")} } }
   let e=lastodd(&self.w,&k.v); let n=self.w.len(); if e==n{ let tail=n>1400&&self.w[n-1204..n-104]==self.w[n-1100..]; if tail{return self.high(k,t,m)} self.reach(t,m,n); return R::High{lap:m,rx:self.rx,ry:self.ry} }
   self.reach(t,m,e);
   if let Some(v)=show.as_mut(){v.push(toks(&self.w,&k.v))} }
  R::Alive }
 // squares met after the farthest incoming joint, up to step e of this lap
 fn reach(&mut self,t:&T,m:i32,e:usize){ let far=t.i.last().map_or(i32::MAX,|z|z.0); let mut s=0; let lim=if far==i32::MAX{2*m+16}else{(far-10).max(2*m+10)}; while s<e&&self.p[s].0 as i32>lim{s+=1}
  for z in &self.p[s..e.min(self.p.len())]{self.rx=self.rx.max(z.0 as i32);self.ry=self.ry.max(z.1 as i32)} }
 fn high(&mut self,_k:&K,t:&T,m:i32)->R{ let w=&self.w; let mut e=w.len()-1; while e>=104&&w[e]==w[e-104]{e-=1} let e=(e+520).min(w.len()); self.reach(t,m,e); R::High{lap:m,rx:self.rx,ry:self.ry} } }
// end of the last piece that is not wall
fn lastodd(w:&[u8],v:&[u8])->usize{let is=|i:usize|i+32<=w.len()&&&w[i..i+32]==v; let mut best=0; let(mut i,mut last)=(0,0); while i+96<=w.len(){ if is(i)&&is(i+32)&&is(i+64){ if i>last{best=i} while is(i){i+=32} last=i }else{i+=1} } if w.len()-last>=96+32{w.len()}else{best}}
fn toks(w:&[u8],v:&[u8])->Vec<usize>{let is=|i:usize|i+32<=w.len()&&&w[i..i+32]==v; let mut r=vec![]; let(mut i,mut last)=(0,0); while i+96<=w.len(){ if is(i)&&is(i+32)&&is(i+64){ if i>last{r.push(i-last)} while is(i){i+=32} last=i }else{i+=1} } r}

const M0:i32=5; // buried squares are first read in lap M0 or later
enum E{High,Lost,Alive(Vec<Vec<usize>>)}
impl W{
 // laps from a to z; with list: squares first read here, in order, before the highway starts
 fn base(&mut self,k:&K,c:&[Vec<u8>],ph:i32,t:&T,laps:i32)->bool{ // board after M0 clean laps, seen = squares read so far
  for z in self.seen.iter_mut(){*z=0} self.fm=-1; if !matches!(self.go(k,c,ph,t,M0,None),R::Alive){return false}
  // go() used walls for M0 laps only; rebuild with walls for all laps
  self.clear(); let ex=t.i.last().map_or(0,|z|z.0); let ey=t.o.last().map_or(0,|z|z.0); self.x0=((8*laps+ex+60)/4)*4+if t.i.len()&1==1{2}else{0}; self.y1=8*laps+ey+80;
  let(xs,ys)=(self.x0,self.y1); for m in 0..KP{ let w=match Self::word(k,c,ph,t,m,xs-6*m,ys-6*m+60){Some(w)=>w,None=>return false}; let(mut x,mut y,mut h)=(xs-6*m,2*m,0usize);
   for &z in &w{let i=at(x,y); if self.now[i]==2{self.ini[i]=z;self.log.push(i as u32)}else if self.now[i]!=z{return false} self.now[i]=z^1; h=(h+if z==1{3}else{1})&3;x+=DX[h];y+=DY[h]} }
  for q in 0..self.log.len(){let i=self.log[q] as usize;self.g[i]=self.ini[i];if self.ini[i]==1{self.seen[i]=2}} // 2: part of the starting wall
  self.old.clear(); matches!(self.laps(k,0,M0,&mut None,true),E::Alive(_)) }
 fn undo(&mut self){while let Some((i,v))=self.old.pop(){self.g[i as usize]=v}}
 fn laps(&mut self,k:&K,a:i32,z:i32,fresh:&mut Option<Vec<(i32,i32)>>,mark:bool)->E{ let mut last=vec![]; let mut fs:HashSet<u32>=HashSet::new();
  for m in a..z{ let(mut x,mut y,mut h)=(self.x0-6*m,2*m,0usize); let stop=self.y1-6*m; self.w.clear();self.p.clear(); let mut n=0usize; let mut res=0;
   while y<stop{ let i=at(x,y); let c=if n<96{k.v[n&31]}else{self.g[i]}; if mark{self.seen[i]|=1}else{self.old.push((i as u32,self.g[i]))} self.g[i]=c^1; self.w.push(c); self.p.push((x as i16,y as i16)); h=(h+if c==1{3}else{1})&3;x+=DX[h];y+=DY[h]; n+=1;
    if x < -O+30||y < -O+30||x>S-O-30||y>S-O-30{res=2;break}
    if n%500==0{ let w=&self.w; if n>1400&&w[n-1204..n-104]==w[n-1100..]{res=1;break} if n>200000{res=2;break} } }
   let e0=if res==0{lastodd(&self.w,&k.v)}else{0}; let dead=res>0||e0==self.w.len(); 
   if let Some(f)=fresh.as_mut(){ let w=&self.w; let mut e=w.len(); if dead{let mut q=w.len()-1; while q>=104&&w[q]==w[q-104]{q-=1} e=(q+110).min(w.len())}
    for q in 96.min(e)..e{ let(px,py)=self.p[q]; let(px,py)=(px as i32,py as i32); let i=at(px,py); if self.seen[i]==0&&px<2*m+40&&py<2*m+60&&fs.insert(i as u32){f.push((px,py))} } }
   if dead{return if res==2{E::Lost}else{E::High}}
   if m>=z-4{last.push(toks(&self.w,&k.v))} }
  E::Alive(last) }
 fn trial(&mut self,k:&K,b:&[(i32,i32)],z:i32,want:bool)->(E,Vec<(i32,i32)>){ for &(x,y) in b{let i=at(x,y);self.old.push((i as u32,self.g[i]));self.g[i]=1} let mut f=if want{Some(vec![])}else{None}; let r=self.laps(k,M0,z,&mut f,false); self.undo(); (r,f.unwrap_or_default()) } }
fn main(){ let a:Vec<String>=env::args().collect(); let k=K{v:b(VS),j:[b(J[0]),b(J[1])]}; let depth:usize=a[2].parse().unwrap(); let th:usize=a[3].parse().unwrap(); let secs:u64=a[4].parse().unwrap(); // secs: limit per case for random triples (DEPTH 3)
 let kinds:Vec<&str>=a[5].split(',').collect();
 let cs:Vec<(String,Vec<Vec<u8>>)>=fs::read_to_string(&a[1]).unwrap().lines().filter(|l|!l.is_empty()).map(|l|{let q:Vec<&str>=l.split(' ').collect();(q[0].to_string(),q[1..].iter().map(|z|b(z)).collect())}).collect();
 let jobs:Vec<(usize,i32,&str)>=(0..cs.len()).flat_map(|c|{let ks=kinds.clone();(0..cs[c].1.len() as i32).flat_map(move|p|{let ks=ks.clone();ks.into_iter().map(move|z|(c,p,z))})}).collect(); let nx=AtomicUsize::new(0); let out=Mutex::new(());
 std::thread::scope(|sc|for _ in 0..th{sc.spawn(||{ let mut w=W::new(); loop{ let q=nx.fetch_add(1,Relaxed); if q>=jobs.len(){break} let(ci,ph,kind)=jobs[q]; let(name,c)=&cs[ci]; let dy=disp(&c[0]).1;
  let t=match kind{"in"=>T{i:vec![(4*G+6,0)],o:vec![]},"out"=>T{i:vec![],o:vec![(dy+4*G,0)]},"none"=>T{i:vec![],o:vec![]},_=>T{i:vec![(4*G+6,0),(4*G+12,0)],o:vec![]}};
  const Z:i32=30; if !w.base(&k,c,ph,&t,Z){let _g=out.lock();println!("{} ph{} {} BASE FAILS",name,ph,kind);continue}
  let(r0,f0)=w.trial(&k,&[],Z,true); let r0s=match r0{E::High=>"highway",E::Lost=>"lost",E::Alive(_)=>"alive"}; let n0=f0.len();
  let mut runs=0usize; let mut hits:BTreeMap<String,(usize,Vec<(i32,i32)>)>=BTreeMap::new(); let mut lost=0; let mut nh=0;
  let mut note=|r:&E,s:&[(i32,i32)],nh:&mut usize,lost:&mut usize|{match r{E::Alive(v)=>{*nh+=1;let e=hits.entry(format!("{:?}",&v[2..])).or_insert((0,s.to_vec()));e.0+=1},E::Lost=>*lost+=1,_=>{}}};
  if depth<3{ for(i,&a1) in f0.iter().enumerate(){ let(r,f1)=w.trial(&k,&[a1],Z,depth>1); runs+=1; note(&r,&[a1],&mut nh,&mut lost); if depth>1{ let pos=f1.iter().position(|z|*z==a1); let pos=match pos{Some(p)=>p,None=>continue}; let _=i;
     for &a2 in &f1[pos+1..]{ let(r,_)=w.trial(&k,&[a1,a2],Z,false); runs+=1; note(&r,&[a1,a2],&mut nh,&mut lost);} } } }
  else{ let t0=std::time::Instant::now(); let mut s=0x9E3779B97F4A7C15u64^((q as u64+1)*104729); let mut rn=|n:usize|{s^=s<<13;s^=s>>7;s^=s<<17;(s>>20) as usize%n};
    while t0.elapsed().as_secs()<secs{ let mut set=vec![f0[rn(n0)]]; let want=3+rn(depth-2); while set.len()<want{ let(r,f)=w.trial(&k,&set,Z,true); runs+=1; note(&r,&set,&mut nh,&mut lost); let p=f.iter().position(|z|z==set.last().unwrap()).map_or(f.len(),|p|p+1); if p>=f.len(){break} let e=(p+400).min(f.len()); set.push(f[p+rn(e-p)]); } if set.len()==want{let(r,_)=w.trial(&k,&set,Z,false);runs+=1;note(&r,&set,&mut nh,&mut lost);} } }
  let _g=out.lock(); println!("{} ph{} {} unaided {} fresh {} runs {} alive {} lost {}",name,ph,kind,r0s,n0,runs,nh,lost); for(k,v) in &hits{println!("   ALIVE {}x {} squares {:?}",v.0,k,v.1)} } });}); }
