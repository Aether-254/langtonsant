// Forward search for defects between two clean half-walls: every (or random) content of a small window
// is run lap after lap until it heals, repeats (with its drift), or destroys the wall.
// usage: forward walls.spec WALL all W ABOVE BELOW DY LAPS        every content of W columns, rows top+ABOVE..top-BELOW
// WALL = number, or L/R for two different walls (left half, right half) with the same number of new rows per lap
//        forward walls.spec WALL neu W ABOVE BELOW DY LAPS        like all, but only contents with the clean charge mod 4 in every column (README, Statement 3)
//        forward walls.spec WALL rnd W ABOVE BELOW DY LAPS N SEED N random contents (a random clean cut, each cell flipped with p=1/4)
// Frame as in walls_spec.py; after every lap the board is moved back by the clean lap shift in y.
use std::{collections::HashMap,env,fs};
const DX:[i32;4]=[0,1,0,-1]; const DY:[i32;4]=[1,0,-1,0]; const O:i32=1024; const TOP:i32=40; const LOW:i32=24; const DM:u64=!0<<LOW;
struct Wall{px:i32,a:i32,b:u32,x0:i32,y0:i32,h0:usize,mir:bool,p:Vec<u64>,t:Vec<u64>,tb:i32}
#[derive(Clone,Copy)] struct Side{ox:i32,oy:i32}
fn sh(v:u64,d:i32)->u64{if d>=0{v<<d}else{v>>-d}}
impl Wall{ fn clean(&self,s:Side,l:i32,x:i32)->u64{sh(self.p[(x-s.ox-self.a*l).rem_euclid(self.px)as usize],s.oy)}
  fn is_start(&self,s:Side,l:i32,x:i32)->bool{(x-self.x0-s.ox-self.a*l).rem_euclid(self.px)==0} }
#[derive(Clone)] struct Bd{lo:i32,hi:i32,c:Vec<u64>} // columns lo..=hi; clean L for x<lo, clean R for x>hi
enum E{Ok,Height,Back,Left,Long}
struct Sim<'a>{w:&'a Wall,v:&'a Wall,g:Vec<u64>,min_read:i32,steps:u64,word:Vec<u8>,rec:bool,xs:i32,xe:i32}
impl<'a> Sim<'a>{
  fn lap(&mut self,l:Side,r:Side,n:i32,b:&mut Bd)->E{ let w=self.w; let v=self.v; let mut x=b.hi.max(b.lo-1)+1; while !w.is_start(r,n,x){x+=1} let xs=x; let lo=b.lo.min(b.hi+1);
    for k in 0..=w.tb{self.g[(x+k+O)as usize]=sh(w.t[(w.tb+k)as usize],r.oy)}
    for c in lo-8..x{self.g[(c+O)as usize]=if c<b.lo{v.clean(l,n,c)}else if c>b.hi{w.clean(r,n,c)}else{b.c[(c-b.lo)as usize]}}
    let mut filled=lo-8; let(mut y,mut h)=(w.y0+r.oy,w.h0); let mut mn=x+1; let mut st=0; self.word.clear();
    loop{ if x<mn{mn=x; if x<filled+2{for c in filled-8..filled{self.g[(c+O)as usize]=v.clean(l,n,c)} filled-=8;}
        if x<b.lo&&h==v.h0&&y==v.y0+l.oy&&v.is_start(l,n,x)&&(1..=2).all(|k|(self.g[(x+k+O)as usize]^sh(v.t[(v.tb+k)as usize],l.oy))&DM==0){break}
        if x<lo-160{return E::Left} }
      if y<2||y>61{return E::Height} if x>xs+w.tb-2{return E::Back} st+=1; if st>30000{return E::Long}
      self.min_read=self.min_read.min(y); let i=(x+O)as usize; let q=self.g[i]>>y&1==1; self.g[i]^=1<<y; if self.rec{self.word.push(q as u8)}
      h=if q!=w.mir{(h+3)&3}else{(h+1)&3}; x+=DX[h]; y+=DY[h]; }
    self.steps+=st as u64; self.xs=xs; self.xe=x; let(u,e)=(x+3,xs+2); let get=|c:i32|self.g[(c+O)as usize]>>w.b;
    let mut nlo=e+1; for c in u..=e{if (get(c)^v.clean(l,n+1,c))&DM!=0{nlo=c;break}}
    if nlo==e+1{while (w.clean(r,n+1,nlo)^v.clean(l,n+1,nlo))&DM==0&&nlo<e+1+w.px{nlo+=1}}
    let mut nhi=u-1; for c in (u..=e).rev(){if (get(c)^w.clean(r,n+1,c))&DM!=0{nhi=c;break}}
    if nhi==u-1{while (w.clean(r,n+1,nhi)^v.clean(l,n+1,nhi))&DM==0&&nhi>u-1-w.px{nhi-=1}}
    b.c.clear(); for c in nlo..=nhi{b.c.push(get(c))} b.lo=nlo;b.hi=nhi; E::Ok } }
fn key(w:&Wall,r:Side,b:&Bd,n:i32)->Vec<u64>{let mut k=vec![(b.lo-r.ox-w.a*n).rem_euclid(w.px)as u64,(b.hi-b.lo+1000)as u64];k.extend(b.c.iter().map(|m|m&DM));k}
#[derive(Default)] struct Tally{heal:u64,stat:u64,mover:u64,unres:u64,deep:u64,esc:[u64;4],cyc:HashMap<Vec<u64>,(u64,i32,i32,Bd)>,wide:Vec<(i32,i32,Bd)>}
impl Default for Bd{fn default()->Self{Bd{lo:0,hi:0,c:vec![]}}}
fn trial(s:&mut Sim,l:Side,r:Side,b0:&Bd,laps:i32,t:&mut Tally){ let(w,v)=(s.w,s.v); let same=(0..w.px).all(|x|v.clean(l,0,x)==w.clean(r,0,x)); let mut b=b0.clone(); let mut hist:Vec<(Vec<u64>,i32)>=vec![(key(w,r,&b,0),b.lo)]; s.min_read=99;
  for n in 0..laps{ match s.lap(l,r,n,&mut b){E::Ok=>{},E::Height=>{t.esc[0]+=1;return},E::Back=>{t.esc[1]+=1;return},E::Left=>{t.esc[2]+=1;return},E::Long=>{t.esc[3]+=1;return}}
    if s.min_read<LOW+w.b as i32{t.deep+=1;return}
    if same&&b.lo>b.hi{t.heal+=1;return}
    let k=key(w,r,&b,n+1); if let Some(i)=hist.iter().rposition(|h|h.0==k){ let m=(hist.len()-i)as i32; let d=b.lo-hist[i].1; if d==0{t.stat+=1}else{t.mover+=1}
      let c=hist[i..].iter().map(|h|&h.0).min().unwrap().clone(); let e=t.cyc.entry(c).or_insert((0,m,d,b0.clone())); e.0+=1; return }
    hist.push((k,b.lo)); }
  t.unres+=1; if t.wide.len()<5{t.wide.push((b.lo,b.hi,b0.clone()))} }
fn main(){ let a:Vec<String>=env::args().collect(); let f=fs::read_to_string(&a[1]).unwrap(); let ids:Vec<usize>=a[2].split('/').map(|x|x.parse().unwrap()).collect(); let mut name=vec![];
  let mut ws:Vec<Wall>=ids.iter().map(|i|{ let q:Vec<&str>=f.lines().nth(*i).unwrap().split(' ').collect(); name.push(q[0].to_string()); let v:Vec<u64>=q[1..].iter().map(|x|x.parse().unwrap()).collect(); let px=v[2]as usize; let tb=v[9]as i32;
    Wall{mir:v[1]==1,px:v[2]as i32,a:v[3]as i32,b:v[4]as u32,x0:v[6]as i32,y0:v[7]as i32,h0:v[8]as usize,tb,p:v[10..10+px].to_vec(),t:v[10+px..].to_vec()} }).collect();
  if ws.len()==1{let w=&ws[0]; let c=Wall{px:w.px,a:w.a,b:w.b,x0:w.x0,y0:w.y0,h0:w.h0,mir:w.mir,p:w.p.clone(),t:w.t.clone(),tb:w.tb}; ws.push(c)}
  else{ let pm=ws[0].px.max(ws[1].px); let am=if ws[0].px==pm{ws[0].a}else{ws[1].a}; for w in ws.iter_mut(){ while w.px<pm{let c=w.p.clone();w.p.extend(c);w.px*=2} assert!((w.a-am)%2==0); w.a=am } assert!(ws[0].b==ws[1].b&&ws[0].mir==ws[1].mir) }
  let(vl,w)=(&ws[0],&ws[1]); let g=|i:usize|a[i].parse::<i64>().unwrap(); let(wd,ab,be,dy,laps)=(g(4)as i32,g(5)as i32,g(6)as i32,g(7)as i32,g(8)as i32); let rows=ab+be+1; let bits=wd*rows; let rnd=a[3]=="rnd"; let mut z:u64=if rnd{g(10)as u64*0x9E3779B97F4A7C15|1}else{1};
  let neu=a[3]=="neu"; let chg=|v:u64|->i32{((v&0x5555555555555555).count_ones()as i32-(v&0xaaaaaaaaaaaaaaaa).count_ones()as i32).rem_euclid(4)}; if neu{assert!(dy==0)} let mut s=Sim{w,v:vl,g:vec![0;2048],min_read:99,steps:0,word:vec![],rec:false,xs:0,xe:0}; println!("wall {} {} W={} rows +{}..-{} dy={} laps<={}",name.join("/"),a[3],wd,ab,be,dy,laps);
  for dx in 0..w.px{ if neu&&dx!=0{continue} if (dx+dy+vl.x0+vl.y0+vl.h0 as i32+w.x0+w.y0+w.h0 as i32)&1!=0{continue} /* x+y+heading keeps its parity */ let mut t=Tally::default(); let mut tot=0u64; for oxr in 0..w.px{ let r=Side{ox:oxr,oy:0}; let l=Side{ox:oxr+dx,oy:dy};
    let sets:Vec<Vec<u64>>=if neu{(0..wd).map(|c|{let msk=((1u64<<rows)-1)<<(TOP-be);let cl=w.clean(r,0,c);(0..1u64<<rows).map(|m|cl&!msk|m<<(TOP-be)).filter(|v|chg(*v)==chg(cl)).collect()}).collect()}else{vec![]};
    let n:u64=if rnd{g(9)as u64/w.px as u64}else if neu{sets.iter().map(|x|x.len()as u64).product()}else{1<<bits}; for i in 0..n{ let mut b=Bd{lo:0,hi:wd-1,c:vec![0;wd as usize]};
      if rnd{ let mut nx=||{z^=z<<13;z^=z>>7;z^=z<<17;z}; let cut=(nx()>>20)as i32%wd; for c in 0..wd{ let m=(nx()&nx())>>8&((1<<rows)-1); let base=if c<cut{vl.clean(l,0,c)}else{w.clean(r,0,c)}; b.c[c as usize]=base^m<<(TOP-be) } }
      else if neu{ let mut q=i; for c in 0..wd as usize{let k=sets[c].len()as u64;b.c[c]=sets[c][(q%k)as usize];q/=k} }
      else{ for c in 0..wd{ let m=i>>(c*rows)&((1<<rows)-1); let msk=((1u64<<rows)-1)<<(TOP-be); let deep=if dy>=0{w.clean(r,0,c)}else{vl.clean(l,0,c)}; b.c[c as usize]=deep&!msk&((1<<TOP)-1)|m<<(TOP-be) } }
      tot+=1; trial(&mut s,l,r,&b,laps,&mut t); } }
   let mut by=HashMap::<(i32,i32),(u64,u64)>::new(); for c in t.cyc.values(){let e=by.entry((c.1,c.2)).or_default();e.0+=1;e.1+=c.0} let mut by:Vec<_>=by.into_iter().collect();by.sort();
   println!(" dx={} dy={} trials={} healed={} stationary={} MOVERS={} unresolved={} wall-destroyed(height,back,left,long)={:?} deep-read={} distinct cycles={} laps-steps={}",dx,dy,tot,t.heal,t.stat,t.mover,t.unres,t.esc,t.deep,t.cyc.len(),s.steps);
   println!("   (laps per repeat, drift): (kinds, trials) {:?}",by);
   let mut c:Vec<_>=t.cyc.iter().collect(); c.sort_by_key(|c|(c.1.2==0,c.0.len(),c.0.clone())); let show=env::var("SHOW").map(|x|x.parse().unwrap()).unwrap_or(4);
   for (_,(n,m,d,b)) in c.iter().take(show){ s.rec=true; let mut ws=vec![]; // replay to the cycle, print one lap word each
     for ox in 0..w.px{ let r=Side{ox:ox,oy:0}; let l=Side{ox:ox+dx,oy:dy}; let mut b2=b.clone(); let mut ok=true; let mut h=vec![]; ws.clear(); for k in 0..laps+2*m{ if let E::Ok=s.lap(l,r,k,&mut b2){h.push((key(w,r,&b2,k+1),b2.lo)); if k>=laps{ws.push((s.word.iter().map(|x|if *x==1{'L'}else{'R'}).collect::<String>(),s.xs-s.xe))}}else{ok=false;break} } let z=h.len(); if ok&&z>*m as usize&&h[z-1].0==h[z-1-*m as usize].0&&h[z-1].1-h[z-1-*m as usize].1==*d{ break } ws.clear(); }
     s.rec=false; println!("   {} m={} drift={} seen {} start lo={} cols={:?} lap words (steps, columns): {:?}",if *d!=0{"MOVER"}else{"joint"},m,d,n,b.lo,b.c.iter().map(|c|c>>(TOP-be-1)).collect::<Vec<_>>(),ws.iter().take(*m as usize).map(|x|(x.0.len(),x.1)).collect::<Vec<_>>()); if show>50{println!("     {:?}",ws.iter().take(*m as usize).map(|x|&x.0).collect::<Vec<_>>())} }
   for x in &t.wide{println!("   unresolved: after {} laps columns {}..{} start {:?}",laps,x.0,x.1,x.2.c.iter().map(|c|c>>(TOP-be-1)).collect::<Vec<_>>())} } }
