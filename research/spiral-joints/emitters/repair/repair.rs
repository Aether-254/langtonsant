// Guided search for a corner that keeps sending out joints. Local model: two long walls of V and one corner, concave or convex.
// A trial changes a few squares near the corner. When the ant is lost, a square that it met for the first time shortly before
// is changed, and the change is kept if the corner lives longer. So the run is repaired step by step instead of flipped at random.
// All changes are made before the first step, so every trial is a start: the corner after twenty laps, with finitely many squares changed.
// Corners that come out regular join the pool.
// Mode "late": climbs towards corners that stay irregular for as many laps as possible after the last changed square was met.
// Usage: repair CORNERS SECONDS THREADS SEED [concave|convex|both [SQUARES [late]]] > LOG   SQUARES: most squares changed in one trial (9)      CORNERS: lines "NAME concave|convex WORD..." (words of successive laps)
use std::{collections::{HashMap,BTreeMap},env,fs,sync::{Mutex,atomic::{AtomicU64,Ordering::*}},time::Instant};
const VS:&str="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; const S:i32=2400; const O:i32=S/2; const DX:[i32;4]=[0,1,0,-1]; const DY:[i32;4]=[1,0,-1,0];
const NEAR:i32=250; /* first visits this close to the corner count */ const KP:i32=20; const M0:i32=20;
fn b(s:&str)->Vec<u8>{s.bytes().map(|c|(c==b'L') as u8).collect()}
fn st(w:&[u8])->String{w.iter().map(|c|if *c==1{'L'}else{'R'}).collect()}
fn at(x:i32,y:i32)->usize{((y+O)*S+x+O) as usize}
struct Rng(u64); impl Rng{fn u(&mut self)->u64{self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;self.0.wrapping_mul(0x2545F4914F6CDD1D)>>16} fn b(&mut self,k:usize)->usize{(self.u()%k as u64) as usize}}
#[derive(Clone)] struct Corner{name:String,vex:bool,w:Vec<Vec<u8>>,off:Vec<i32>} // off: how many squares before the common mark the word starts
#[derive(Clone,PartialEq,Debug)] struct Pc{h:u64,len:u32,net:i32,at:u32,x:i32,y:i32,ex:i32,ey:i32} // start and end square
struct W{g:Vec<u8>,seen:Vec<u32>,ep:u32,log:Vec<(u32,u8)>,w:Vec<u8>,p:Vec<(i16,i16)>,laps:i32,xs:i32,ys:i32,vex:bool,v:Vec<u8>,f:Vec<usize>} // f: changed squares
struct Res{dead:bool,time:u64,fresh:Vec<(i32,i32,u64,i32)>,pc:Vec<Vec<Pc>>,words:Vec<Vec<u8>>} // fresh: square, time, lap
impl W{
 fn new(v:&[u8])->W{let n=(S*S) as usize;W{g:vec![0;n],seen:vec![0;n],ep:0,log:vec![],w:vec![],p:vec![],laps:0,xs:0,ys:0,vex:false,v:v.to_vec(),f:vec![]}}
 // corner mark of lap m
 fn mark(&self,m:i32)->(i32,i32){if self.vex{(-2*m,2*m)}else{(2*m,2*m)}}
 fn start(&self,m:i32)->(i32,i32){(self.xs-6*m,2*m)}
 fn stop(&self,m:i32)->i32{self.ys-6*m}
 fn past(&self,y:i32,m:i32)->bool{if self.vex{y<= -self.stop(m)}else{y>=self.stop(m)}}
 // paint the walls from the words of the first laps, then run M0 laps
 fn base(&mut self,c:&Corner,laps:i32)->bool{ self.vex=c.vex; self.laps=laps; self.xs=((8*laps+100)/4)*4; self.ys=8*laps+100;
  for v in self.g.iter_mut(){*v=0} let mut ini:HashMap<usize,(u8,u8)>=HashMap::new(); let mut log=vec![];
  for m in 0..KP{ let k=(m as usize)%c.w.len(); let(mut x,mut y)=self.start(m); let a=self.mark(m).0+c.off[k]; if (x-a)&3!=0{return false}
   let mut w=vec![]; for _ in 0..(x-a)/4{w.extend(&self.v)} w.extend(&c.w[k]); let mut h=0usize; let mut q=0; loop{ let z=if q<w.len(){w[q]}else{self.v[(q-w.len())%32]}; if q>=w.len()&&(q-w.len())%32==0&&((if self.vex{-y}else{y})>=self.ys+100-10*m||q>60000){break}
    let i=at(x,y); match ini.get(&i){None=>{ if m>=15&&q>=64&&z==1{return false} ini.insert(i,(z,z^1));log.push(i)} Some(&(f,n))=>{if n!=z{return false} ini.insert(i,(f,z^1));}} h=(h+if z==1{3}else{1})&3;x+=DX[h];y+=DY[h];q+=1;
    if x.abs()>O-20||y.abs()>O-20{return false} } if q>60000{return false} }
  for i in log{self.g[i]=ini[&i].0} for z in self.seen.iter_mut(){*z=0} self.ep=1; self.log.clear();
  let mut r=Res{dead:false,time:0,fresh:vec![],pc:vec![],words:vec![]}; for m in 0..M0{ if !self.lap(m,&mut r,0){return false} } 
  if r.pc[1..].iter().any(|p|p.iter().filter(|z|z.net!=0).count()!=1){return false}
  for m in 0..M0{ if r.pc[m as usize].len()!=r.pc[(m as usize)%c.w.len()+0].len()&&m>2{return false} }
  self.log.clear(); self.ep=2; true }
 fn undo(&mut self){while let Some((i,v))=self.log.pop(){self.g[i as usize]=v}}
 // one lap; false: lost
 fn lap(&mut self,m:i32,r:&mut Res,words:usize)->bool{ let(mut x,mut y)=self.start(m); let mut h=0usize; self.w.clear();self.p.clear(); let(cx,cy)=self.mark(m); let mut n=0usize; let mut done=false;
  while !done{ let i=at(x,y); let c0=self.g[i]; let c=if n<96{self.v[n&31]}else{c0}; if self.seen[i]<self.ep{ self.seen[i]=self.ep; if n>=96&&(x-cx).abs()<NEAR&&(y-cy).abs()<NEAR||self.f.contains(&i){r.fresh.push((x,y,r.time+n as u64,m))} }
   self.log.push((i as u32,c)); self.g[i]=c^1; self.w.push(c); self.p.push((x as i16,y as i16)); h=(h+if c==1{3}else{1})&3;x+=DX[h];y+=DY[h]; n+=1;
   if n&31==0||self.past(y,m){ if self.past(y,m)&&n>=96{ // the lap ends if the ant is on the clean second wall
      let w=&self.w; let e=n; if (0..32).any(|s|(0..64).all(|q|w[e-64+q]==self.v[(q+s)&31])){done=true} else if n&511==0&&n>30000{r.time+=n as u64;r.dead=true;return false} }
    if n%512==0{ let w=&self.w; if n>1500&&w[n-1144..n-104]==w[n-1040..]{r.time+=n as u64;r.dead=true;return false} if n>60000{r.time+=n as u64;r.dead=true;return false} } }
   if x.abs()>O-8||y.abs()>O-8{r.time+=n as u64;r.dead=true;return false} }
  r.time+=n as u64; let ps=self.pieces(); if ps.is_empty(){r.dead=true;return false} if words>0{for p in &ps{ if p.net!=0{r.words.push(self.w[p.at as usize..(p.at+p.len) as usize].to_vec())}}} r.pc.push(ps); true }
 // pieces between runs of at least three V
 fn pieces(&self)->Vec<Pc>{ let w=&self.w; let v=&self.v[..]; let is=|i:usize|i+32<=w.len()&&&w[i..i+32]==v; let mut r=vec![]; let(mut i,mut last)=(0,0);
  while i+96<=w.len(){ if is(i)&&is(i+32)&&is(i+64){ if i>last{ let q=&w[last..i]; let mut h=0xcbf29ce484222325u64; let mut net=0i32; for &z in q{h=(h^(z as u64+1)).wrapping_mul(0x100000001b3); net+=if z==1{-1}else{1}}
     let k=(net-(q.len() as i32/32)*0).rem_euclid(4); let net=if k==0{0}else{1}; let a=self.p[last]; let e=self.p[i]; r.push(Pc{h,len:q.len() as u32,net,at:last as u32,x:a.0 as i32,y:a.1 as i32,ex:e.0 as i32,ey:e.1 as i32}) } while is(i){i+=32} last=i }else{i+=1} } r }
 fn trial(&mut self,f:&[(i32,i32)],words:bool)->Res{ self.ep+=1; self.f=f.iter().map(|z|at(z.0,z.1)).collect(); for &(x,y) in f{let i=at(x,y);self.log.push((i as u32,self.g[i]));self.g[i]^=1}
  let mut r=Res{dead:false,time:0,fresh:vec![],pc:vec![],words:vec![]}; for m in M0..self.laps{ if !self.lap(m,&mut r,words as usize){break} } self.undo(); r }
}
// corner key per lap (word of the turning piece, counted in the frame of its mark), pieces before and after it
fn shape(w:&W,r:&Res)->Vec<(u64,usize,usize)>{ r.pc.iter().enumerate().map(|(k,p)|{ let q=p.iter().position(|z|z.net!=0); match q{Some(q)=>{let(cx,cy)=w.mark(M0+k as i32); let z=&p[q]; (z.h^((z.ex-cx) as u64).wrapping_mul(0x9E3779B97F4A7C15)^((z.ey-cy) as u64).wrapping_mul(0xD1B54A32D192ED03),q,p.len()-q-1)},None=>(0,99,99)} }).collect() }
fn period(s:&[(u64,usize,usize)],need:usize)->Option<usize>{ let n=s.len(); (1..=24).find(|&p|n>=2*p+need&&(n-p-need..n).all(|i|s[i].0==s[i-p].0)) }
// first lap from which the corner repeats every 1, 2 or 3 laps up to the end
fn settle(s:&[(u64,usize,usize)])->usize{ let n=s.len(); (1..=3).map(|p|{let mut i=n; while i>p&&s[i-1].0==s[i-1-p].0{i-=1} if i==n{n}else{i-p}}).min().unwrap() }
fn late(pool:&[Corner],secs:u64,th:usize,seed:u64,most:usize,v:&[u8]){ const L:i32=60; let t0=Instant::now(); let out=Mutex::new(HashMap::<(usize,u64),()>::new()); let runs=AtomicU64::new(0); let hist:Mutex<BTreeMap<(usize,bool),u64>>=Mutex::new(BTreeMap::new());
 std::thread::scope(|sc|for t in 0..th{ let(out,runs,hist)=(&out,&runs,&hist); sc.spawn(move||{ let mut rng=Rng((seed*1000+t as u64+1).wrapping_mul(0x9E3779B97F4A7C15)|1); let mut w=W::new(v); let mut wl=W::new(v);
  // score: laps between the last changed square that was met and the lap from which the corner is regular (or lost)
  let score=|w:&W,r:&Res,f:&[(i32,i32)]|->(usize,usize,Vec<(u64,usize,usize)>){ let s=shape(w,r); let used=r.fresh.iter().filter(|z|f.contains(&(z.0,z.1))).map(|z|(z.3-M0) as usize).max().unwrap_or(0); (settle(&s).saturating_sub(used),used,s) };
  while t0.elapsed().as_secs()<secs{ let c=&pool[rng.b(pool.len())]; if !w.base(c,L){continue} let mut h:BTreeMap<(usize,bool),u64>=BTreeMap::new(); let mut f:Vec<(i32,i32)>=vec![]; let mut r=w.trial(&f,false); let mut sc=0; let mut best=0; let mut stale=0; let mut n=0u64;
   while stale<2500&&t0.elapsed().as_secs()<secs{ let mut f2=f.clone(); if !f2.is_empty()&&(rng.b(3)==0||f2.len()>=most){let k=rng.b(f2.len());f2.remove(k);} 
    if f2.len()<most&&(f2.len()<=f.len())&&rng.b(4)>0{ let near=r.fresh.iter().take_while(|z|z.3<M0+10).count(); if near>0{let q=r.fresh[rng.b(near)]; if !f2.contains(&(q.0,q.1)){f2.push((q.0,q.1))}} }
    if f2==f{stale+=1;continue} let r2=w.trial(&f2,false); n+=1; let(s2,used,sh)=score(&w,&r2,&f2); *h.entry((s2.min(40),r2.dead)).or_default()+=1;
    if s2+(rng.b(8)==0) as usize>=sc{ f=f2;r=r2;sc=s2; if sc>best{best=sc;stale=0; if sc>=10{ // look at it for longer
      let key=sh.last().map_or(0,|z|z.0); if wl.base(c,112){ let rl=wl.trial(&f,false); let(sl,ul,shl)=score(&wl,&rl,&f); let cnt:Vec<usize>=shl.iter().map(|z|z.1+z.2).collect(); let mut o=out.lock().unwrap(); if o.insert((sl,key),()).is_none(){
       let tag=if !rl.dead&&sl+ul+20>shl.len(){"ODD"}else if !rl.dead{"SLOW"}else{"LOST"}; let len:Vec<u32>=rl.pc.iter().map(|z|z.iter().filter(|q|q.net!=0).map(|q|q.len).sum()).collect(); println!("{} {} waits {} used {} laps {} squares {:?} counts {:?} lens {:?}",tag,c.name,sl,ul,shl.len(),f,cnt,len); } } } }else{stale+=1} }else{stale+=1} }
   runs.fetch_add(n,Relaxed); let mut g=hist.lock().unwrap(); for(k,v) in h{*g.entry(k).or_default()+=v} } }); });
 println!("SUMMARY late seconds {} trials {} (waited laps, lost): number {:?}",t0.elapsed().as_secs(),runs.load(Relaxed),hist.lock().unwrap()); }
fn main(){ let a:Vec<String>=env::args().collect(); let v=b(VS); let secs:u64=a[2].parse().unwrap(); let th:usize=a[3].parse().unwrap(); let seed:u64=a[4].parse().unwrap(); let kind=a.get(5).map_or("both",|z|z); let most:usize=a.get(6).map_or(9,|z|z.parse().unwrap());
 let mut pool:Vec<Corner>=vec![]; { let mut w=W::new(&v); for l in fs::read_to_string(&a[1]).unwrap().lines(){ let q:Vec<&str>=l.split(' ').collect(); if q.len()<3||(kind!="both"&&q[1]!=kind){continue} let ws:Vec<Vec<u8>>=q[2..].iter().map(|z|b(z)).collect(); let k=ws.len();
   let mut ok=false; for t in 0..(if k==1{1}else{7}){ let off=(0..k).map(|i|if i==0{(3-t as i32).max(0)*4}else{(t as i32-3).max(0)*4}).collect(); let c=Corner{name:q[0].into(),vex:q[1]=="convex",w:ws.clone(),off}; if w.base(&c,33){pool.push(c);ok=true;break} } if !ok{println!("SKIP {}",q[0])} } }
 println!("POOL {} corners: {}",pool.len(),pool.iter().map(|c|c.name.clone()).collect::<Vec<_>>().join(" ")); let n0=pool.len();
 if a.get(7).map_or(false,|z|z=="late"){late(&pool,secs,th,seed,most,&v);return}
 let block=a.get(7).map_or(false,|z|z=="block"); let mut known:HashMap<u64,usize>=HashMap::new(); { let mut w=W::new(&v); for(i,c) in pool.iter().enumerate(){ w.base(c,33); let r=w.trial(&[],false); for s in shape(&w,&r){known.insert(s.0,i);} } }
 let pool=Mutex::new(pool); let known=Mutex::new(known); let out=Mutex::new(()); let stats:Mutex<BTreeMap<String,u64>>=Mutex::new(BTreeMap::new()); let runs=AtomicU64::new(0); let t0=Instant::now();
 std::thread::scope(|sc|for t in 0..th{ let(pool,known,out,stats,runs,v)=(&pool,&known,&out,&stats,&runs,&v); sc.spawn(move||{ let mut rng=Rng((seed*1000+t as u64+1).wrapping_mul(0x9E3779B97F4A7C15)|1); let mut w=W::new(v); let mut wl=W::new(v);
  while t0.elapsed().as_secs()<secs{ let(ci,c)={let p=pool.lock().unwrap(); let i=if rng.b(2)==0{rng.b(n0)}else{rng.b(p.len())}; (i,p[i].clone())}; if !w.base(&c,33){*stats.lock().unwrap().entry("base fails".into()).or_default()+=1;continue}
   let mut lst:BTreeMap<String,u64>=BTreeMap::new(); let clean=w.trial(&[],false); let frame=clean.fresh.clone();
   for _ in 0..60{ // one climb: start with a few squares outside, then repair
    let mut f:Vec<(i32,i32)>=vec![]; if block{ let m=w.mark(M0+1+rng.b(8) as i32); let s=if c.vex{-1}else{1}; let(x0,y0)=(m.0+s*(rng.b(40) as i32-16),m.1+rng.b(40) as i32-16); let(bw,bh,d)=(3+rng.b(6) as i32,3+rng.b(6) as i32,2+rng.b(3)); for x in 0..bw{for y in 0..bh{ if rng.b(d)==0{f.push((x0+x,y0+y))} }} }
    for _ in 0..if block{0}else{1+rng.b(3)}{ let z=if rng.b(3)>0&&!frame.is_empty(){let q=frame[rng.b(frame.len().min(700))];(q.0,q.1)}else{let k=M0+1+rng.b(8) as i32;let m=w.mark(k);let s=if c.vex{-1}else{1};(m.0+s*(rng.b(34) as i32-12),m.1+rng.b(34) as i32-12)}; if !f.contains(&z){f.push(z)} }
    if f.is_empty(){continue} let mut r=w.trial(&f,false); let mut n=1; let mut stale=0;
    while r.dead&&stale<24&&f.len()<most{ // a square met for the first time in the last part of the run
     let l=r.fresh.len(); if l==0{break} let end=r.time; // highways also meet new squares: go back before the last 1500 steps with some chance
     let hi=r.fresh.iter().rposition(|z|z.2+1100<end).map_or(0,|q|q+1); let hi=(hi+rng.b(60)).min(l).max(1); let bx=1+rng.b(7); let back=1+rng.b(1<<bx); let q=r.fresh[hi.saturating_sub(back)]; let mut f2=f.clone(); if rng.b(8)==0&&f2.len()>1{let k=rng.b(f2.len());f2.remove(k);} if f2.contains(&(q.0,q.1)){stale+=1;continue} f2.push((q.0,q.1));
     let r2=w.trial(&f2,false); n+=1; if !r2.dead||r2.time>r.time+200{f=f2;r=r2;stale=0}else{stale+=1} }
    runs.fetch_add(n,Relaxed); *lst.entry("climbs".into()).or_default()+=1; if r.dead{continue}
    // alive for the short window: look at it for longer
    let s=shape(&w,&r); let last=s.last().unwrap().0; { let k=known.lock().unwrap(); if k.contains_key(&last)&&rng.b(20)>0&&s.last().unwrap().1+s.last().unwrap().2==0{*lst.entry("alive, known corner".into()).or_default()+=1;continue} }
    if !wl.base(&c,112){*lst.entry("long base fails".into()).or_default()+=1;continue} let r=wl.trial(&f,true); if r.dead{*lst.entry("lost between lap 13 and 92 of the trial".into()).or_default()+=1; let s=shape(&wl,&r); if s.len()>60{let _g=out.lock();println!("LATE {} laps {} squares {:?}",c.name,s.len(),f)} continue}
    let s=shape(&wl,&r); let n=s.len(); let used=r.fresh.iter().filter(|z|f.contains(&(z.0,z.1))).map(|z|z.3-M0).max().unwrap_or(0) as usize; let cnt:Vec<usize>=s.iter().map(|z|z.1+z.2).collect(); let rises=(used+14..n).filter(|&i|cnt[i]>*cnt[used+4..i].iter().max().unwrap()).count();
    { let z=&s[used+4..n]; let k=if z.is_empty(){0}else{z[z.len()-1].1+z[z.len()-1].2}; if k>0{*lst.entry(format!("  pieces on the walls at the end: {}",k.min(9))).or_default()+=1} if rises>0{*lst.entry(format!("  pieces sent out later than 14 laps after the last change: {}",rises.min(9))).or_default()+=1} }
    match period(&s,16){ Some(p)=>{ *lst.entry(format!("regular, period {}",p)).or_default()+=1; let key=s[n-1].0; let new={let mut k=known.lock().unwrap(); let new=!k.contains_key(&key); if new{for z in &s[n-p..]{k.insert(z.0,ci);}} new};
       if p>2||rises>0{ let _g=out.lock(); println!("{} period {} rises {} {} used {} squares {:?} counts {:?} lens {:?}",if p>2||rises>1{"INTEREST"}else{"RISE"},p,rises,c.name,used,f,cnt,r.pc[n-p..].iter().map(|z|z.iter().map(|q|q.len).collect::<Vec<_>>()).collect::<Vec<_>>()); }
       if new&&p<=12&&r.words.len()==n{ // words of one period, placed at the marks
         let mut kmin=i32::MAX; let ph=(M0 as usize+n-p)%p; let mut off=vec![0;p]; let mut ws=vec![vec![];p]; for i in n-p..n{ let q=r.pc[i].iter().find(|z|z.net!=0).unwrap(); let d=q.x-wl.mark(M0+i as i32).0; kmin=kmin.min(d); let j=(M0 as usize+i)%p; off[j]=d; ws[j]=r.words[i].clone(); } let _=(ph,kmin);
         let c2=Corner{name:format!("g{}_{}",ws.iter().map(|z|z.len().to_string()).collect::<Vec<_>>().join("_"),key%997),vex:c.vex,w:ws,off}; let good=w.base(&c2,33); let ok2=w.base(&c,33); debug_assert!(ok2);
         let _g=out.lock(); println!("NEW {} {} from {} squares {:?} before {} after {} fits {}\n  {} off {:?} {}",c2.name,if c2.vex{"convex"}else{"concave"},c.name,f,s[n-1].1,s[n-1].2,good,c2.name,c2.off,c2.w.iter().map(|z|st(z)).collect::<Vec<_>>().join(" ")); if good{pool.lock().unwrap().push(c2)} } }
     None=>{ *lst.entry("NOT PERIODIC in 92 laps".into()).or_default()+=1; let _g=out.lock(); println!("ODD {} squares {:?} used {} rises {} counts {:?} lens {:?}",c.name,f,used,rises,cnt,r.pc.iter().map(|z|z.iter().filter(|q|q.net!=0).map(|q|q.len).sum::<u32>()).collect::<Vec<_>>()); } } }
   let mut g=stats.lock().unwrap(); for(k,v) in lst{*g.entry(k).or_default()+=v} } }); });
 println!("SUMMARY seconds {} trials {} pool {} {:?}",t0.elapsed().as_secs(),runs.load(Relaxed),pool.lock().unwrap().len(),stats.lock().unwrap()); }
