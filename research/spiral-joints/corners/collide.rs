use std::{collections::{HashMap,BTreeMap},sync::{Mutex,atomic::{AtomicUsize,Ordering::*}},env,fs};
const S:usize=3072; const O:usize=S/2*S+S/2;
const D:[isize;4]=[S as isize,1,-(S as isize),-1];
const VS:&str="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
#[derive(Clone)] struct St{g:Vec<u8>,p:usize,h:usize}
impl St{ #[inline] fn go(&mut self,n:usize,out:&mut Vec<u8>){ for _ in 0..n{ let c=self.g[self.p]; out.push(c); self.g[self.p]=c^1; self.h=if c==1{(self.h+3)&3}else{(self.h+1)&3}; self.p=(self.p as isize+D[self.h]) as usize; } } }
type Tok=(usize,Vec<u8>,usize); // number of V, the fixed word after it, start
fn tokens(w:&[u8],v:&[u8])->Vec<Tok>{ let v3=[v,v,v].concat(); let mut r=vec![]; let mut i=0;
  while i+96<=w.len(){ if w[i]==v3[0]&&w[i..i+96]==v3[..]{ let mut j=i; while j+32<=w.len()&&&w[j..j+32]==v{j+=32} r.push((i,j)); i=j }else{i+=1} }
  (0..r.len().saturating_sub(1)).map(|k|((r[k].1-r[k].0)/32,w[r[k].1..r[k+1].0].to_vec(),r[k].0)).collect() }

// each stable joint: (V increment, word, drift along the wall; None for a corner)
type J=(isize,Vec<u8>,Option<isize>);
#[derive(Clone,PartialEq,Eq,Hash,PartialOrd,Ord,Debug)] enum Res{Highway,Edge,Reg(Vec<J>),Other}
fn xy(p:u32)->(isize,isize){((p as usize%S) as isize,(p as usize/S) as isize)}
fn canon(mut x:Vec<J>)->Vec<J>{let mut b=x.clone(); for _ in 0..x.len(){x.rotate_left(1); if x<b{b=x.clone()}} b}
fn classify(w:&[u8],q:&[u32],v:&[u8])->Res{ let mut t=tokens(w,v); t.pop(); let n=t.len();
  for p in 1..=100{ if n<3*p+1{break}
    if (n-3*p..n-2*p).all(|i|t[i].1==t[i+p].1&&t[i+p].1==t[i+2*p].1&&t[i+2*p].0+t[i].0==2*t[i+p].0){
      let dir=|i:usize|{let a=xy(q[t[i].2]);let b=xy(q[t[i].2+32]);((b.0-a.0)/4,(b.1-a.1)/4)};
      let r:Vec<J>=(n-1-p..n-1).map(|i|{ let e=|i:usize|xy(q[t[i].2+32*t[i].0]); let d=dir(i); let(a,b)=(e(i),e(i-p));
        let dr=if dir(i+1)==d{Some((a.0-b.0)*d.0+(a.1-b.1)*d.1)}else{None}; (t[i].0 as isize-t[i-p].0 as isize,t[i].1.clone(),dr)}).collect();
      if r.iter().any(|x|x.0!=0){return Res::Reg(canon(r))} } } Res::Other }
struct W{g:St,w:Vec<u8>,q:Vec<u32>}
impl W{fn trial(&mut self,b:&St,f:&[usize],v:&[u8],max:usize)->Res{ self.g.g.copy_from_slice(&b.g);self.g.p=b.p;self.g.h=b.h;for &c in f{self.g.g[c]^=1} self.w.clear();self.q.clear();
  while self.w.len()<max{ for _ in 0..10000{self.q.push(self.g.p as u32);self.g.go(1,&mut self.w)} let n=self.w.len(); let w=&self.w; if n>=5200&&w[n-5200..n-104]==w[n-5096..]{return Res::Highway}
   let(x,y)=(self.g.p%S,self.g.p/S); if x<240||x>S-240||y<240||y>S-240{return if n>=1500&&w[n-1500..n-104]==w[n-1396..]{Res::Highway}else{Res::Edge}} } classify(&self.w,&self.q,v)}}
fn batch(name:&str,b:&St,js:&[Vec<usize>],v:&[u8],max:usize,base:&Res)->BTreeMap<Res,(usize,Vec<usize>)>{
  let nx=AtomicUsize::new(0); let m=Mutex::new(BTreeMap::<Res,(usize,Vec<usize>)>::new());
  std::thread::scope(|sc|for _ in 0..6{sc.spawn(||{let mut w=W{g:b.clone(),w:vec![],q:vec![]}; loop{let i=nx.fetch_add(1,Relaxed); if i>=js.len(){break} let mut r=w.trial(b,&js[i],v,max); if r==Res::Other{r=w.trial(b,&js[i],v,4000000)} m.lock().unwrap().entry(r).or_insert((0,js[i].clone())).0+=1; }});});
  let m=m.into_inner().unwrap(); let c=|f:&dyn Fn(&Res)->bool|m.iter().filter(|x|f(x.0)).map(|x|x.1.0).sum::<usize>();
  let bw:Vec<Vec<u8>>=if let Res::Reg(r)=base{r.iter().filter(|x|x.2.is_some()).map(|x|x.1.clone()).collect()}else{vec![]};
  let mut lens=BTreeMap::<(usize,isize),usize>::new(); let mut mv=vec![];
  for(r,(n,ex)) in &m{ if let Res::Reg(j)=r{ for x in j{ if let Some(d)=x.2{ if !bw.contains(&x.1){*lens.entry((x.1.len(),d)).or_default()+=n} } } if j.iter().any(|x|x.0<0||x.2.map_or(false,|d|d!=0)){mv.push((n,ex,j))} } }
  println!("[{}] trials={} highway={} same={} new={} ({} kinds) other={} edge={} MOVING={}",name,js.len(),c(&|r|*r==Res::Highway),c(&|r|r==base),c(&|r|matches!(r,Res::Reg(_))&&r!=base),m.keys().filter(|r|matches!(r,Res::Reg(_))&&*r!=base).count(),c(&|r|*r==Res::Other),c(&|r|*r==Res::Edge),mv.iter().map(|x|*x.0).sum::<usize>());
  println!("   new scars (len,drift):count {:?}",lens);
  for x in mv.iter().take(8){println!("   MOVER n={} flips={:?} {:?}",x.0,x.1,x.2.iter().map(|y|(y.0,y.1.len(),y.2)).collect::<Vec<_>>())}
  if let Some(x)=m.get(&Res::Other){println!("   OTHER ex {:?}",x.1)} m }
fn combos(c:&[usize],k:usize)->Vec<Vec<usize>>{let mut r=vec![];for i in 0..c.len(){r.push(vec![c[i]]);if k>1{for j in i+1..c.len(){r.push(vec![c[i],c[j]]);if k>2{for l in j+1..c.len(){r.push(vec![c[i],c[j],c[l]])}}}}}r}
fn thin(mut x:Vec<Vec<usize>>,cap:usize)->Vec<Vec<usize>>{let mut s=88172645463325252u64;let n=x.len();for i in 0..cap.min(n){s^=s<<13;s^=s>>7;s^=s<<17;x.swap(i,i+(s as usize)%(n-i))}x.truncate(cap);x}


fn par<T:Sync,R:Send>(b:&St,js:&[T],f:impl Fn(&mut W,&T)->R+Sync)->Vec<R>{ let nx=AtomicUsize::new(0); let o=Mutex::new(vec![]); std::thread::scope(|sc|for _ in 0..2{sc.spawn(||{let mut w=W{g:b.clone(),w:vec![],q:vec![]}; loop{let i=nx.fetch_add(1,Relaxed);if i>=js.len(){break} let r=f(&mut w,&js[i]); o.lock().unwrap().push((i,r));}});}); let mut o=o.into_inner().unwrap(); o.sort_by_key(|x|x.0); o.into_iter().map(|x|x.1).collect() }
fn main(){ let a:Vec<String>=env::args().collect(); let f=fs::read_to_string(format!("{}.txt",a[1])).unwrap(); let max:usize=2500000; let mut li=f.lines(); let h:Vec<isize>=li.next().unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
  let at=|x:isize,y:isize|((S as isize/2+50+y)*S as isize+S as isize/2-50+x) as usize; let un=|c:usize|((c%S) as isize-(S as isize/2-50),(c/S) as isize-(S as isize/2+50));
  let mut b=St{g:vec![0;S*S],p:at(h[1],-h[0]),h:h[2] as usize};
  for(r,l) in li.enumerate(){for(c,ch) in l.bytes().enumerate(){if ch==b'X'{b.g[at(c as isize,-(r as isize))]=1}}}
  let v:Vec<u8>=VS.bytes().map(|c|(c==b'L') as u8).collect(); let mut w=vec![]; b.go(200000,&mut w); let mut t0=200000;
  let tot0=std::time::Instant::now();
  for parity in 0..2{ let mut z=W{g:b.clone(),w:vec![],q:vec![]}; let base=z.trial(&b,&[],&v,2500000); let Res::Reg(ref bj)=base else{panic!("{:?}",base)}; let p=bj.len();
  let bw:HashMap<Vec<u8>,usize>=bj.iter().map(|x|(x.1.clone(),x.1.len())).collect(); let tk=tokens(&z.w[..400000],&v); let tq=z.q[..400000].to_vec();
  println!("== {} t0={} p={}",a[1],t0,p);
  for r in 1..=p{ let n=tk[r].0; if tk[r+p].0!=n||tk[r+2*p].0!=n||n<12{continue}
    let c0=tk[r].2+32*(n/2); let dv=tq[c0+32] as isize-tq[c0] as isize; let after=tk[r].1.len(); let before=tk[r-1].1.len();
    let mut cells:Vec<usize>=tq[c0-32..c0+64].iter().map(|&x|x as usize).collect();cells.sort();cells.dedup();
    let js:Vec<_>=combos(&cells,3);
    // writer = still regular-looking after 160k steps, and the last extra words are short
    let ws=par(&b,&js,|w,q|{ if w.trial(&b,q,&v,160000)==Res::Highway{return None} let l:Vec<(usize,usize)>=tokens(&w.w,&v).iter().filter(|t|!bw.contains_key(&t.1)).map(|t|(t.2,t.1.len())).collect(); if l.len()<3||l.iter().rev().take(3).any(|x|x.1>700)||l.last().unwrap().0<120000{None}else{Some((l.iter().map(|x|x.1).collect::<Vec<_>>(),q.clone()))}});
    let mut ks=BTreeMap::<Vec<usize>,Vec<usize>>::new(); let mut nw=0; for x in ws{if let Some((k,q))=x{nw+=1;ks.entry(k).or_insert(q);}}
    println!("--- wall {} V={} corners {}->{} writers={} distinct={} [{:?}]",r,n,before,after,nw,ks.len(),tot0.elapsed());
    let ty:Vec<Vec<usize>>=ks.values().cloned().collect(); if ty.is_empty(){continue}
    for (k,q) in ks.iter().take(12){println!("    type {:?} flips {:?}",&k[..k.len().min(9)],q.iter().map(|&c|un(c)).collect::<Vec<_>>())}
    let hw=(n/2) as isize-3; let mk=|l:&[(usize,isize)]|{let mut f:Vec<usize>=vec![];for &(i,d) in l{for &c in &ty[i]{let c=(c as isize+dv*d) as usize;if let Some(j)=f.iter().position(|&x|x==c){f.remove(j);}else{f.push(c)}}} f};
    let nt=ty.len().min(12); let mut js:Vec<(usize,Vec<(usize,isize)>)>=vec![];
    for i in 0..ty.len(){for d in -hw..=hw{js.push((1,vec![(i,d)]))}}
    for i in 0..nt{for j in 0..nt{for d in 0..=12{ if d==0&&i>=j{continue} js.push((2,vec![(i,-(d/2)),(j,d-d/2)]))}}}
    let nt3=ty.len().min(4); for i in 0..nt3{for j in 0..nt3{for k in 0..nt3{for d in [1isize,2,3,4,6]{for e in [1isize,2,3,4,6]{js.push((3,vec![(i,-d),(j,0),(k,e)]))}}}}}
    let res=par(&b,&js,|w,(_,l)|{ let f=mk(l); let r=w.trial(&b,&f,&v,max); let t=tokens(&w.w,&v); let mut near=99; let mut last=(0usize,0usize); let mut sig=vec![]; let mut chaos=false;
      for i in 0..t.len(){ if !bw.contains_key(&t[i].1){ let n=t[i].1.len(); if n>1000{ if !chaos{sig.push(n/1000*1000)} chaos=true; continue} if chaos{continue}
          let d=if after==49{t.get(i+1).map_or(99,|x|if x.1.len()==49{x.0}else{99})}else if i>0&&t[i-1].1.len()==49{t[i].0}else{99}; near=near.min(d); last=(t[i].2,n); sig.push(n)} }
      let k=sig.len().saturating_sub(4); (r,f,near,last,sig[k..].to_vec(),w.w.len()) });
    // classes: per number of scars
    let mut cl=BTreeMap::<(usize,String),usize>::new(); let mut hs=BTreeMap::<Vec<usize>,usize>::new(); let mut ex=BTreeMap::<Res,(usize,Vec<usize>,usize,(usize,usize))>::new();
    for ((ns,_),(r,f,near,last,sig,len)) in js.iter().zip(res){ let c=match &r{Res::Highway=>if near<=4{*hs.entry(sig).or_default()+=1;"highway after reaching corner"}else{"highway before corner"},x if *x==base=>if near<=4{"BASE after reaching corner"}else{"base, scar never at corner"},Res::Reg(_)=>"NEW REGULAR",Res::Other=>"other",Res::Edge=>"edge"}; *cl.entry((*ns,c.into())).or_default()+=1; if r!=Res::Highway{ex.entry(r).or_insert((0,f,near,last)).0+=1; let _=len;} }
    for (k,n) in &cl{println!("    scars={} {:<32} {}",k.0,k.1,n)} println!("    distinct highway collision signatures {}: {:?}",hs.len(),hs.iter().take(8).collect::<Vec<_>>());
    for (r,(n,f,near,last)) in &ex{ println!("    EX n={} nearest={} last_scar_word={:?} flips={:?} -> {}",n,near,last,f.iter().map(|&c|un(c)).collect::<Vec<_>>(),if *r==base{"BASE".into()}else if let Res::Reg(j)=r{format!("{:?}",j.iter().map(|x|(x.0,x.1.len(),x.2)).collect::<Vec<_>>())}else{format!("{:?}",r)}) }
  }
  // advance exactly one lap for the other parity
  let d=tk[1+p].2-tk[1].2; b.go(d,&mut w); t0+=d; }
  println!("DONE {:?}",tot0.elapsed()); }
