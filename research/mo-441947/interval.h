// Binary64 outward arithmetic for the lobe calculation.  No library exp,
// log or sqrt is trusted in the interval verification. See Proof.md.
#pragma once
#ifdef __FAST_MATH__
#error Fast-math breaks this verification
#endif
static_assert(sizeof(double)==8 && sizeof(unsigned long long)==8 &&
              __DBL_MANT_DIG__==53 && __DBL_MAX_EXP__==1024, "IEEE binary64 required");
extern "C" int printf(const char*,...);
extern "C" void exit(int);
inline void require(bool x,int line) {
    if (!x) {printf("verification stopped at line %d\n",line);exit(2);}
}
#define CHECK(x) require((x),__LINE__)
using U64=unsigned long long;
inline double absd(double x){return x<0?-x:x;}
inline double mn(double x,double y){return x<y?x:y;}
inline double mx(double x,double y){return x>y?x:y;}
inline double step(double x,int dir) {
    // Next representable number in the chosen direction, including at zero.
    CHECK(x>=-1e290 && x<=1e290);
    if (x==0) return dir*0x1p-1074;
    U64 b;
    __builtin_memcpy(&b,&x,8);
    b+=(x<0?-dir:dir);
    __builtin_memcpy(&x,&b,8);
    return x;
}
inline double up(double x){return step(x,1);}
inline double dn(double x){return step(x,-1);}
struct I {
    double l,h;
    I():l(0),h(0){}
    I(double x):l(x),h(x){}
    I(double a,double b):l(a),h(b){}
    double mid()const{return (l+h)*.5;}
    double norm()const{return mx(absd(l),absd(h));}
};
inline I near(double x) {return {dn(x),up(x)};}
inline I operator+(I a,I b){return {dn(a.l+b.l),up(a.h+b.h)};}
inline I operator-(I a,I b){return {dn(a.l-b.h),up(a.h-b.l)};}
inline I operator-(I a){return {-a.h,-a.l};}
inline I operator*(I a,I b) {
    double c=a.l*b.l,d=a.h*b.l,e=a.l*b.h,f=a.h*b.h;
    return {dn(mn(mn(c,d),mn(e,f))),up(mx(mx(c,d),mx(e,f)))};
}
inline I operator*(double a,I b) {
    if(a>=0)return {dn(a*b.l),up(a*b.h)};
    return {dn(a*b.h),up(a*b.l)};
}
inline I operator*(I a,double b){return b*a;}
inline I rec(I b){CHECK(b.l>0);return {dn(1/b.h),up(1/b.l)};}
inline I operator/(I a,I b){return a*rec(b);}
inline I operator/(I a,double b){CHECK(b>0);return {dn(a.l/b),up(a.h/b)};}
inline I sq(I a) {
    double l=a.l*a.l, h=a.h*a.h;
    return {(a.l<=0 && a.h>=0)?0:dn(mn(l,h)),up(mx(l,h))};
}
inline I pos(I a){return {mx(0,a.l),mx(0,a.h)};}
inline I power(I a,int n){I p=1;while(n){if(n&1)p=p*a;n>>=1;if(n)a=sq(a);}return p;}

// Divide argument by 64. Degree 19 at |t|<=1, with remainder < 2e-18.
inline I Exp(I z) {
    CHECK(z.h<=64);
    if(z.h<-64)return {0,0x1p-64};
    bool under=z.l<-64;
    I x(dn(mx(-64,z.l)/64),up(z.h/64));
    I y=1;
    for(int i=19;i>=1;--i)y=1+(x*y)/double(i);
    y=y+I(-2e-18,2e-18);
    for(int i=0;i<6;i++)y=sq(y);
    if(under)y.l=0;
    return y;
}
// sum_{k>=0} t^k/(2k+j); t is the square of an atanh argument.
// For t<=0.112 the tail after 18 terms is less than 10^(-18).
inline I series(I t,int j){
    CHECK(t.l>=0 && t.h<=.112);
    I y(0,.04);  // coefficient of t^18, with all later terms
    for(int k=17;k>=0;--k)y=near(1./(2*k+j))+t*y;
    return y;
}
inline I Ln(I z){
    CHECK(z.l>0 && z.h<=64);
    int n=0;
    while(z.h>2){z=I(.5*z.l,.5*z.h);n++;}
    while(z.h<1){z=I(2*z.l,2*z.h);n--;}
    I t=(z-1)/(z+1);
    return 2*t*series(sq(t),1)+double(n)*near(0.69314718055994530942);
}
// g(c,x)=(log(1+cx)-cx)/c^2, evaluated also at and near c=0.
inline I G(double c,I x) {
    I z=c*x;
    if(z.l>=-.5 && z.h<=1) {
        I r=rec(2+z),t=z*r;
        return sq(x)*(-r+2*t*sq(r)*series(sq(t),3));
    }
    return (Ln(1+z)-z)/sq(I(c));
}
inline I Gc(double c,I x) {
    if(c==0)return x*sq(x)/3.;
    return (-2*G(c,x)-sq(x)/(1+c*x))/c;
}
inline void startup() {
    volatile double t=0x1p-1022;
    CHECK(t*.5>0 && up(1)==1+0x1p-52 && dn(-1)==-1-0x1p-52);
    CHECK(up(-1)==-1+0x1p-53 && dn(1)==1-0x1p-53);
    CHECK(dn(0)<0 && up(0)>0);
}
// Gauss-Legendre formula on [-1,1]. The four positive constants are
// enclosed in centre.py independently, without trusting decimal conversion.
inline I node(int i) {
    I n=near(i==0||i==4 ? 0.90617984593866399280 : 0.53846931010568309104);
    return i==2?I(0):(i<2?-n:n);
}
inline I weight(int i) {
    if(i==2)return near(128./225);
    return near(i==0||i==4 ? 0.23692688505618908751 : 0.47862867049936646804);
}
