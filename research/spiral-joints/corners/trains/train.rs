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
struct W{fl:Vec<(i32,i32)>,fm:i32,rx:i32,ry:i32,g:Vec<u8>,ini:Vec<u8>,now:Vec<u8>,log:Vec<u32>,w:Vec<u8>,p:Vec<(i16,i16)>}
#[derive(Debug)] enum R{Bad,Phase,High{lap:i32,rx:i32,ry:i32},Alive,Lost(i32,&'static str)}
const G:i32=5; const KP:i32=9;
fn disp(w:&[u8])->(i32,i32,usize){let(mut x,mut y,mut h)=(0,0,0);for c in w{h=(h+if *c==1{3}else{1})&3;x+=DX[h];y+=DY[h]}(x,y,h)}
impl W{
 fn new()->W{let n=(S*S) as usize;W{fl:vec![],fm:-1,rx:-999,ry:-999,g:vec![0;n],ini:vec![2;n],now:vec![2;n],log:vec![],w:vec![],p:vec![]}}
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
fn main(){ let a:Vec<String>=env::args().collect(); let k=K{v:b(VS),j:[b(J[0]),b(J[1])]}; let depth:usize=a[2].parse().unwrap(); let th:usize=a[3].parse().unwrap(); let cap:usize=a[4].parse().unwrap();
 let cs:Vec<(String,Vec<Vec<u8>>)>=fs::read_to_string(&a[1]).unwrap().lines().filter(|l|!l.is_empty()).map(|l|{let q:Vec<&str>=l.split(' ').collect();(q[0].to_string(),q[1..].iter().map(|z|b(z)).collect())}).collect();
 if depth==0{ let mut w=W::new(); for l in std::io::stdin().lines(){let l=l.unwrap();let q:Vec<&str>=l.split('|').collect(); let ps=|s:&str|s.split(';').filter(|z|!z.is_empty()).map(|z|{let(a,b)=z.split_once(',').unwrap();(a.parse().unwrap(),b.parse().unwrap())}).collect::<Vec<(i32,i32)>>();
   let c=&cs.iter().find(|z|z.0==q[0]).unwrap().1; let t=T{i:ps(q[2]),o:ps(q[3])}; let mut sh=vec![]; let r=w.go(&k,c,q[1].parse().unwrap(),&t,50,Some(&mut sh)); println!("{}|{:?}|{:?}",l,r,sh)} return}
 let jobs:Vec<(usize,i32)>=(0..cs.len()).flat_map(|c|(0..cs[c].1.len() as i32).map(move|p|(c,p))).collect(); let nx=AtomicUsize::new(0); let out=Mutex::new(());
 std::thread::scope(|sc|for _ in 0..th{sc.spawn(||{ let mut w=W::new(); loop{ let q=nx.fetch_add(1,Relaxed); if q>=jobs.len(){break} let(ci,ph)=jobs[q]; let(name,c)=&cs[ci];
  let mut sh=vec![]; let r0=w.go(&k,c,ph,&T{i:vec![],o:vec![]},50,Some(&mut sh)); if !matches!(r0,R::Alive){let _g=out.lock();println!("{} ph{} CONTROL FAILS {:?}",name,ph,r0);continue}
  if depth==99 { // positive control: two random flips near the corner while joints arrive
   let dy=disp(&c[0]).1; let mut s=0x1234567u64*(q as u64+3); let mut rn=|n:i32|{s^=s<<13;s^=s>>7;s^=s<<17;((s>>20)%n as u64) as i32};
   for(nm,t) in [("single",T{i:vec![(4*G+6,0)],o:vec![]}),("double",T{i:vec![(4*G+6,0),(4*G+12,0)],o:vec![]})]{ let mut kinds:BTreeMap<String,(usize,Vec<(i32,i32)>,i32)>=BTreeMap::new(); let mut h=0;
    for _ in 0..cap{ w.fm=8+rn(5); let m=w.fm; w.fl=(0..2).map(|_|(2*m-14+rn(34),2*m-10+rn(dy+24))).collect(); let r=w.go(&k,c,ph,&t,36,None); if matches!(r,R::Alive){h+=1; let mut sh=vec![]; let r2=w.go(&k,c,ph,&t,100,Some(&mut sh)); let e=kinds.entry(format!("{:?} {:?}",r2,&sh[sh.len()-2..])).or_insert((0,w.fl.clone(),w.fm)); e.0+=1;} }
    let _g=out.lock(); println!("FLIPS {} ph{} {} trials {} alive {} {:?}",name,ph,nm,cap,h,kinds) } w.fl.clear(); w.fm=-1; continue }
  if depth>=100 { // sampled long trains: DEPTH=100+seconds per corner phase
   let secs=(depth-100) as u64; let t0=std::time::Instant::now(); let dy=disp(&c[0]).1; let mut s=0x9E3779B97F4A7C15u64^((q as u64+1)*7919); let mut rn=|n:i32|{s^=s<<13;s^=s>>7;s^=s<<17;((s>>20)%n as u64) as i32};
   let(mut runs,mut hi,mut hits,mut skip)=(0,0,0,0); let mut sig:HashSet<u64>=HashSet::new(); let mut late=0;
   while t0.elapsed().as_secs()<secs{ let ni=rn(9); let no=rn(9); if ni+no<4{continue} let gm=1+rn(6); let mut t=T{i:vec![],o:vec![]};
    let mut x=4*G; for z in 0..ni{let p=rn(2); let mut a=x+6-2*p+4*if z==0{rn(3)}else{rn(gm)}; if z>0{ let pp=t.i[z as usize-1].1; a=t.i[z as usize-1].0+6+2*pp-2*p+4*rn(gm)+if pp!=p{4}else{0}; } t.i.push((a,p)); x=a}
    let mut y=dy+4*G; for z in 0..no{let p=rn(2); let mut a=y+2*p+4*rn(3); if z>0{let pp=t.o[z as usize-1].1; a=t.o[z as usize-1].0+6-2*pp+2*p+4*rn(gm)+if pp!=p{4}else{0};} t.o.push((a,p)); y=a}
    match w.go(&k,c,ph,&t,36,None){ R::Phase|R::Bad=>skip+=1, R::High{lap,..}=>{runs+=1;hi+=1;late=late.max(lap); let n=w.w.len(); let mut h=0xcbf29ce484222325u64; for z in &w.w[n.min(400)..n.saturating_sub(1200).max(n.min(400))]{h=(h^*z as u64).wrapping_mul(0x100000001b3)} sig.insert(h);}, r=>{runs+=1;hits+=1; let mut sh=vec![]; let r2=w.go(&k,c,ph,&t,120,Some(&mut sh)); let _g=out.lock(); println!("HIT {} ph{} {:?} {:?} -> long {:?} {:?}",name,ph,t,r,r2,&sh[8..sh.len().min(34)])} } }
   let _g=out.lock(); println!("SAMPLE {} ph{} runs {} highway {} hits {} not possible {} different last laps {} latest death lap {}",name,ph,runs,hi,hits,skip,sig.len(),late); continue }
  let dy=disp(&c[0]).1; let mut st:BTreeMap<(usize,&str),usize>=BTreeMap::new(); let mut lapmax=0; let mut seen=HashSet::new(); let mut fr=VecDeque::new();
  for p in 0..2{fr.push_back(T{i:vec![(4*G+6-2*p,p)],o:vec![]});fr.push_back(T{i:vec![],o:vec![(dy+4*G+2*p,p)]})}
  let mut n=0; let mut capped=false; let mut hits=0;
  while let Some(t)=fr.pop_front(){ if !seen.insert(t.clone()){continue} n+=1; if n>cap{capped=true;break} let d=t.i.len()+t.o.len(); let mut r=w.go(&k,c,ph,&t,30,None); if !matches!(r,R::High{..}|R::Bad|R::Phase){r=w.go(&k,c,ph,&t,46,None)}
   let lab=match &r{R::Bad=>"contradiction",R::Phase=>"phase",R::High{..}=>"highway",R::Alive=>"ALIVE",R::Lost(_,z)=>z}; *st.entry((d,lab)).or_insert(0)+=1;
   match r{ R::Alive=>{hits+=1; let mut sh=vec![]; let r2=w.go(&k,c,ph,&t,150,Some(&mut sh)); let _g=out.lock(); println!("HIT {} ph{} {:?} -> long {:?} laps 8.. {:?} last {:?}",name,ph,t,r2,&sh[8..22.min(sh.len())],&sh[sh.len().saturating_sub(4)..]);}
    R::High{lap,rx,ry}=>{ lapmax=lapmax.max(lap); if d<depth{
      let(x0,_)=t.i.last().cloned().unwrap_or((2*2*G-6,0)); let mut x=x0+2; while x-30<=rx{ if x>=4*G-2 {for p in 0..2{let mut z=t.clone();z.i.push((x,p));fr.push_back(z)}} x+=2}
      let(y0,_)=t.o.last().cloned().unwrap_or((dy+4*G-6,0)); let mut y=y0+2; while y-6<=ry{ if y>=dy+4*G-2 {for p in 0..2{let mut z=t.clone();z.o.push((y,p));fr.push_back(z)}} y+=2} } } _=>{} } }
  let _g=out.lock(); println!("{} ph{} nodes {} {} hits {} latest death lap {} {:?}",name,ph,n,if capped{"CAPPED"}else{"complete to depth"},hits,lapmax,st); } });}); }
