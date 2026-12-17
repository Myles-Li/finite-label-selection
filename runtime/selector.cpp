// Two independent draws from the same normalized proposal. Floating-point research code.
#include <algorithm>
#include <array>
#include <cmath>
#include <random>
#include <vector>
#include <cstdint>
using namespace std;
#ifdef _WIN32
#define API extern "C" __declspec(dllexport)
#else
#define API extern "C"
#endif
struct Coins {
  mt19937_64 gen;
  explicit Coins(uint64_t s):gen(s){}
  double u(){return (gen()>>11)*0x1p-53;}
};
struct Swap {int i,j;double a,b;};
struct Code {int lo,hi;double right;};
struct Kernel {
  int m;
  double scale,deficit=0;
  vector<double> mass,cap,rate,keep;
  vector<Swap> changes;
  explicit Kernel(int n):m(n),scale((2.*m-1.)/4),mass(m),cap(m),rate(m),keep(m){}
  Code code(double p,double q)const{
    if(q<=0||p*scale>=(m-1)*q)return {m-1,m-1,0};
    double v=p*scale/q;
    int l=min(int(v),m-2);
    return {l,l+1,min(1.,v-l)};
  }
  bool plan(int n,const double *p,const double *q,bool reference=false){
    if(reference){
      for(int t=0;t<n;t++){
        auto c=code(p[t],q[t]);
        double r=c.right*q[t];
        mass[c.lo]+=q[t]-r;mass[c.hi]+=r;
      }
    }else{
      // Clamp the ratio before conversion. Every positive q has two adjacent bins.
      // At the right endpoint use a unit upper weight. Preserve summation order.
      for(int t=0;t<n;t++){
        double w=q[t];
        if(w==0)continue;
        double z=min(double(m-1),p[t]*scale/w);
        int j=min(m-2,int(z));
        double right=(z-j)*w;
        mass[j]+=w-right;mass[j+1]+=right;
      }
    }
    // Never interpret underflow of a nonempty zero-rate cell as a free direct return.
    if(mass[0]>0 && mass[0]*mass[0]==0)return false;
    double s=0,t=0;
    for(int i=0;i<m;i++){
      s+=mass[i]; cap[i]=i/scale; t+=cap[i]*mass[i];
      deficit=max(deficit,s*s-t);
    }
    s=0;
    int first=0;
    for(int j=0;j<m;j++){
      if(!mass[j])continue;
      double b=s+mass[j];
      double w=(s*s>=deficit ? s+b : max(0.,(b*b-deficit)/mass[j]));
      if(j==0)w=0;
      w=min(s+b,w);
      keep[j]=w/(s+b);rate[j]=w;s=b;
      // A FIFO of slack rows. Each exchange retires the slack row or fixes j.
      while(rate[j]>cap[j]){
        while(first<j && (!mass[first]||rate[first]>=cap[first]))++first;
        if(first>=j)break; // Only possible up to rounding error.
        int i=first;
        double slack=mass[i]*(cap[i]-rate[i]),excess=mass[j]*(rate[j]-cap[j]);
        double moved=min(slack,excess);
        double amount=moved/(rate[j]-rate[i]);
        changes.push_back({i,j,min(1.,amount/mass[i]),min(1.,amount/mass[j])});
        if(slack<=excess){rate[i]=cap[i];++first;}else rate[i]+=moved/mass[i];
        if(slack>=excess){rate[j]=cap[j];break;}else rate[j]-=moved/mass[j];
      }
    }
    return true;
  }
  int mark(double p,double q,Coins& c)const{
    auto a=code(p,q);
    int z=c.u()<a.right?a.hi:a.lo;
    for(auto it=changes.rbegin();it!=changes.rend();++it){
      if(z==it->i){if(c.u()<it->a)z=it->j;}
      else if(z==it->j && c.u()<it->b)z=it->i;
    }
    return z;
  }
  double used(double p,double q)const{
    auto a=code(p,q);
    return q*((1-a.right)*rate[a.lo]+a.right*rate[a.hi]);
  }
};
static int draw(int n, const double* p, double u){
  int last=-2;
  for(int i=0;i<n;i++)if(p[i]>0){
    last=i;if(u<p[i])return i;u-=p[i];
  }
  return last;
}
// m=0 is sequential rejection. A negative m requests a single draw from p.
API int at_cdf(int n,const double* p,double u){return draw(n,p,u);}
static int selectImpl(int n,const double* p,const double* q,int x,int y,int m,uint64_t seed,double* info,bool reference){
  if(n<=0 || (m>=0 && (x<0 || x>=n || !(q[x]>0) || y>=n || y < -1 ||
      (m>=2 && y<0) || (y>=0 && !(q[y]>0)))))return -1;
  Coins c(seed);
  info[0]=-1;info[1]=0;info[2]=0;
  if(m<0)return draw(n,p,c.u());
  if(m==0){
    double u=c.u();
    if(p[x]>=q[x] || u*q[x]<p[x]){info[1]=1;return x;}
    vector<double> v(n);
    double z=0;
    for(int i=0;i<n;i++)z+=(v[i]=max(0.,p[i]-q[i]));
    if(y>=0){
      if(!(z>0))return -2;
      double u2=c.u();
      if(v[y]>0 && (v[y]>=z*q[y] || u2*z*q[y]<v[y])){info[1]=1;return y;}
      double a=0;
      for(int i=0;i<n;i++)a+=(v[i]=max(0.,v[i]-z*q[i]));
      z=a;
    }
    return draw(n,v.data(),c.u()*z);
  }
  if(m<2)return -1;
  Kernel k(m); if(!k.plan(n,p,q,reference))return -2;
  info[0]=1-k.deficit;info[2]=double(k.changes.size());
  int a=k.mark(p[x],q[x],c), b=k.mark(p[y],q[y],c);
  if(c.u()<k.keep[max(a,b)]){info[1]=1;return a>=b?x:y;}
  if(!(k.deficit>0))return -2;
  double r=c.u()*k.deficit;
  int last=-2;
  for(int i=0;i<n;i++){
    double v=p[i]-k.used(p[i],q[i]);
    if(v>0){last=i;if(r<v)return i;r-=v;}
  }
  return last;
}
API int select2(int n,const double* p,const double* q,int x,int y,int m,uint64_t seed,double* info){
  return selectImpl(n,p,q,x,y,m,seed,info,false);
}
API int reference2(int n,const double* p,const double* q,int x,int y,int m,uint64_t seed,double* info){
  return selectImpl(n,p,q,x,y,m,seed,info,true);
}
// Diagnostic only. Recover the full conditional channel and residual vector for enumeration.
API double export2(int n,const double* p,const double* q,int m,double* R,double* keep,double* residual){
  if(m<2 || n<1)return -1;
  Kernel k(m); if(!k.plan(n,p,q))return -2;
  copy(k.keep.begin(),k.keep.end(),keep);
  for(int j=0;j<n;j++){
    auto c=k.code(p[j],q[j]);
    double *a=R+j*m;
    fill(a,a+m,0.);
    a[c.lo]+=1-c.right;a[c.hi]+=c.right;
    for(auto it=k.changes.rbegin();it!=k.changes.rend();++it){
      double x=a[it->i]*it->a-a[it->j]*it->b;
      a[it->i]-=x;a[it->j]+=x;
    }
    residual[j]=p[j]-k.used(p[j],q[j]);
  }
  return k.deficit;
}
