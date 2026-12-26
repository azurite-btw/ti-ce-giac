// kreader.cc: cuts the typed line into tokens for the parser (FlowCE: by hand, in place of flex's tables in input_lexer.cc).
// A token is the longest text that a sign, a word, a number or a name can make.
#include "giacPCH.h"
#ifdef HAVE_CONFIG_H
#include "config.h"
#endif
#ifdef FLOWCE_READER
#include "gen.h"
#include "input_lexer.h"
#include "help.h"
#include "identificateur.h"
#include "usual.h"
#include "derive.h"
#include "intg.h"
#include "subst.h"
#include "vecteur.h"
#include "plot.h"
#include "ti89.h"
#include "prog.h"
#include "rpn.h"
#include "moyal.h"
#include "input_parser.h"
#define YYSTYPE gen
#define YY_EXTRA_TYPE context const *
#include "lexer.h"

int confirm(const char * msg1,const char * msg2,bool acexit=false);

#ifndef NO_NAMESPACE_GIAC
namespace giac {
#endif // ndef NO_NAMESPACE_GIAC

  int lock_syms_mutex(){ return 0; }
  void unlock_syms_mutex(){}
  sym_string_tab & syms(){
    static sym_string_tab * ans=0;
    if (!ans) ans=new sym_string_tab;
    return * ans;
  }
  bool tri1(const lexer_tab_int_type & a,const lexer_tab_int_type & b){
    return strcmp(a.keyword,b.keyword)<0;
  }
  const lexer_tab_int_type lexer_tab_int_values []={
#include "lexer_tab_int.h"
  };
  const lexer_tab_int_type * const lexer_tab_int_values_begin = lexer_tab_int_values;
  const lexer_tab_int_type * const lexer_tab_int_values_end = lexer_tab_int_values+sizeof(lexer_tab_int_values)/sizeof(lexer_tab_int_type);

  // the line being read; the token's text ends with a 0, the character that was there is in hold
  struct reader {
    const context * ctx;
    int pos;
    char * token;
    char hold,text[1];
  };

  // What a sign or a word gives. after: index_status, what a following [ ! or ' means (1: after a value,
  // 0: not, 2: as before). kind: the token's value, none, function f with v arguments, number v, constant v
  enum { NONE=0, FUNC=4, INT=8, CST=12 };
  enum { C_LIST,C_THETA,C_I,C_PI,C_EULER,C_UINF,C_PINF,C_MINF,C_UNDEF,C_ANS,C_E,C_DEG };
  struct meaning {
    signed char v;
    unsigned char how; // after+kind
    short token;
    const unary_function_ptr * f;
  };
  // (pointers, not char s[6]: the tables must be constant for the compiler, or they are filled in at each start, in RAM)
  struct word_t { const char * s; meaning m; };
  const short T_WRONG=2; // no such token: a syntax error

  // by first character, the usual ones first; the longest first within one
  static const word_t signs[]={
    {"(",{0,0+INT,T_BEGIN_PAR,0}},
    {")",{0,1,T_END_PAR,0}},
    {"+",{2,0+FUNC,T_PLUS,at_plus}},
    {"->",{0,0,T_MAPSTO,0}},
    {"-",{2,0+FUNC,T_PLUS,at_binary_minus}},
    {"**",{2,0+FUNC,T_POW,at_pow}},
    {"*",{2,0+FUNC,T_DIV,at_prod}},
    {"^",{2,0+FUNC,T_POW,at_pow}},
    {"/}",{0,1,T_VECT_END,0}},
    {"/",{2,0+FUNC,T_DIV,at_division}},
    {",,",{0,0,T_VIRGULE,0}},
    {",]",{0,1,T_VECT_END,0}},
    {",",{0,0,T_VIRGULE,0}},
    {"==",{2,0+FUNC,T_TEST_EQUAL,at_same}},
    {"=>",{2,0+FUNC,TI_STO,at_sto}},
    {"=",{2,0+FUNC,T_EQUAL,at_equal}},
    {"]",{0,1,T_VECT_END,0}},
    {"...",{2,0+FUNC,T_INTERVAL,at_interval}},
    {"..",{2,0+FUNC,T_INTERVAL,at_interval}},
    {".+",{2,0+FUNC,T_PLUS,at_pointplus}},
    {".-",{2,0+FUNC,T_PLUS,at_pointminus}},
    {".*",{2,0+FUNC,T_DIV,at_pointprod}},
    {"./",{2,0+FUNC,T_DIV,at_pointdivision}},
    {".^",{2,0+FUNC,T_POW,at_pointpow}},
    {"<>",{2,0+FUNC,T_TEST_EQUAL,at_different}},
    {"<=",{2,0+FUNC,T_TEST_EQUAL,at_inferieur_egal}},
    {"<",{2,0+FUNC,T_TEST_EQUAL,at_inferieur_strict}},
    {">=",{2,0+FUNC,T_TEST_EQUAL,at_superieur_egal}},
    {">",{2,0+FUNC,T_TEST_EQUAL,at_superieur_strict}},
    {":=",{2,0+FUNC,T_AFFECT,at_sto}},
    {":;",{1,0+INT,T_SEMI,0}},
    {":",{0,0,T_DEUXPOINTS,0}},
    {";",{0,0+INT,T_SEMI,0}},
    {"!=",{2,0+FUNC,T_TEST_EQUAL,at_different}},
    {"||",{2,0+FUNC,T_AND_OP,at_ou}},
    {"|",{2,0+FUNC,T_PIPE,at_tilocal}},
    {"{/",{_TABLE__VECT,0+INT,T_VECT_DISPATCH,0}},
    {"{",{0,0,T_BLOC_BEGIN,0}},
    {"}",{0,1,T_BLOC_END,0}},
    {"%%%{",{0,0,T_SPOLY1_BEGIN,0}},
    {"%%%}",{0,1,T_SPOLY1_END,0}},
    {"%%%",{2,2+FUNC,T_MOD,at_quorem}},
    {"%%{",{0,0,T_ROOTOF_BEGIN,0}},
    {"%%}",{0,1,T_ROOTOF_END,0}},
    {"%%",{2,0+FUNC,T_MOD,at_iquorem}},
    {"%{",{_SET__VECT,0+INT,T_VECT_DISPATCH,0}},
    {"%}",{0,1,T_VECT_END,0}},
    {"%",{0,0+INT,T_MOD,0}},
    {"$",{2,0+FUNC,T_DOLLAR,at_dollar}},
    {"&&",{2,0+FUNC,T_AND_OP,at_and}},
    {"&",{2,0+FUNC,T_PLUS,at_plus}},
    {"~",{1,0+FUNC,T_NOT,at_bitnot}},
  };

  // sorted (as strcmp does); a word with its [ is one token
  static const word_t words[]={
    {"Ans",{C_ANS,1+CST,T_LITERAL,0}},
    {"Digits",{0,0+FUNC,T_DIGITS,at_Digits}},
    {"PI",{C_PI,1+CST,T_LITERAL,0}},
    {"Pi",{C_PI,1+CST,T_LITERAL,0}},
    {"VARS",{0,0+FUNC,T_UNARY_OP,at_VARS}},
    {"all_trig_solutions",{1,0+FUNC,T_DIGITS,at_all_trig_solutions}},
    {"and",{2,0+FUNC,T_AND_OP,at_and}},
    {"angle_radian",{0,0+FUNC,T_DIGITS,at_angle_radian}},
    {"approx_mode",{0,0+FUNC,T_DIGITS,at_approx_mode}},
    {"assume[",{_ASSUME__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"at",{2,0+FUNC,T_UNARY_OP,at_at}},
    {"bloc",{1,0+FUNC,T_UNARY_OP,at_bloc}},
    {"complex_mode",{1,0+FUNC,T_DIGITS,at_complex_mode}},
    {"complex_variables",{0,0+FUNC,T_DIGITS,at_complex_variables}},
    {"e",{C_E,1+CST,T_NUMBER,0}},
    {"epsilon",{0,0+FUNC,T_DIGITS,at_epsilon}},
    {"equal",{2,0+FUNC,T_UNARY_OP,at_equal}},
    {"euler_gamma",{C_EULER,1+CST,T_LITERAL,0}},
    {"folder[",{_FOLDER__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"group[",{_GROUP__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"i",{C_I,1+CST,T_LITERAL,0}},
    {"i[",{_INTERVAL__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"ifte",{3,0+FUNC,T_IFTE,at_ifte}},
    {"inf",{C_PINF,1+CST,T_LITERAL,0}},
    {"infinity",{C_UINF,1+CST,T_LITERAL,0}},
    {"keep_algext",{1,0+FUNC,T_DIGITS,at_keep_algext}},
    {"line[",{_LINE__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"list",{C_LIST,0+CST,T_TYPE_ID,0}},
    {"list(",{_LIST__VECT,0+INT,T_BEGIN_PAR,0}},
    {"list[",{_LIST__VECT,0+INT,T_VECT_DISPATCH,0}},
    {"log",{1,1+FUNC,T_UNARY_OP,at_ln}}, // (after 1: log[ gives a base)
    {"minus_inf",{C_MINF,1+CST,T_LITERAL,0}},
    {"mod",{0,0+INT,T_MOD,0}},
    {"neg",{1,0+FUNC,T_UNARY_OP,at_neg}},
    {"not",{1,0+FUNC,T_UNARY_OP,at_not}},
    {"not in",{1,2+FUNC,T_IN,at_not}},
    {"oo",{C_PINF,1+CST,T_LITERAL,0}},
    {"op",{1,0+FUNC,T_UNARY_OP,at_feuille}},
    {"or",{2,0+FUNC,T_AND_OP,at_ou}},
    {"pi",{C_PI,1+CST,T_LITERAL,0}},
    {"plus_inf",{C_PINF,1+CST,T_LITERAL,0}},
    {"pnt[",{_PNT__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"point[",{_POINT__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"poly1[",{_POLY1__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"polyedre[",{_POLYEDRE__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"proba_epsilon",{0,0+FUNC,T_DIGITS,at_proba_epsilon}},
    {"purge",{1,0+FUNC,T_UNARY_OP,at_purge}},
    {"randnorm",{1,0+FUNC,T_UNARY_OP,at_randNorm}},
    {"restart",{1,0+FUNC,T_RETURN,at_restart}},
    {"rgba[",{_RGBA__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"same",{1,0+FUNC,T_UNARY_OP,at_same}},
    {"scientific_format",{0,0+FUNC,T_DIGITS,at_scientific_format}},
    {"seq[",{_SEQ__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"set[",{_SET__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"spreadsheet[",{_SPREAD__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"subs",{2,0+FUNC,T_UNARY_OP,at_subs}},
    {"tuple[",{_TUPLE__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"undef",{C_UNDEF,1+CST,T_LITERAL,0}},
    {"unsigned_inf",{C_UINF,1+CST,T_LITERAL,0}},
    {"vector[",{_VECTOR__VECT,2+INT,T_VECT_DISPATCH,0}},
    {"xor",{2,0+FUNC,T_AND_OP,at_xor}},
    {"\xc2\xb0",{C_DEG,1+CST,T_LITERAL,0}}, // °
    {"\xc2\xb2",{2,1+INT,T_SQ,0}}, // ²
    {"\xc3\xbf",{0,2,T_END_INPUT,0}}, // ÿ, put at the end of every line
    {"\xce\xb8",{C_THETA,1+CST,T_SYMBOL,0}},
    {"\xcf\x80",{C_PI,1+CST,T_LITERAL,0}},
    {"\xe2\x84\xaf",{C_E,1+CST,T_NUMBER,0}},
    {"\xe2\x86\x92",{0,0,T_MAPSTO,0}}, // →
    {"\xe2\x88\x8f",{1,0+FUNC,T_UNARY_OP,at_product}},
    {"\xe2\x88\x92",{2,0+FUNC,T_PLUS,at_binary_minus}},
    {"\xe2\x88\x9a",{2,0+FUNC,T_NOT,at_sqrt}},
    {"\xe2\x89\xa0",{2,0+FUNC,T_TEST_EQUAL,at_different}},
    {"\xe2\x89\xa4",{2,0+FUNC,T_TEST_EQUAL,at_inferieur_egal}},
    {"\xe2\x89\xa5",{2,0+FUNC,T_TEST_EQUAL,at_superieur_egal}},
    {"\xe2\x96\xb6",{2,0+FUNC,TI_STO,at_sto}},
    {"\xe2\x96\xba",{2,0+FUNC,TI_STO,at_sto}},
  };

  static __attribute__((noinline)) const word_t * find_sign(const char * s){
    const word_t * p=signs,* end=signs+sizeof(signs)/sizeof(word_t);
    for (char c=*s;p!=end;++p){
      if (*p->s==c && !strncmp(p->s,s,strlen(p->s)))
	return p;
    }
    return 0;
  }

  static __attribute__((noinline)) const meaning * find_word(const char * s){
    int a=0,b=sizeof(words)/sizeof(word_t);
    while (a<b){
      int m=(a+b)/2,c=strcmp(words[m].s,s);
      if (!c) return &words[m].m;
      if (c<0) a=m+1; else b=m;
    }
    return 0;
  }

  static bool name_start(unsigned char c){
    return c<0x80?((c|32)>='a' && (c|32)<='z'):(c!=0xee && c!=0xff);
  }

  static bool name_char(unsigned char c){
    return name_start(c) || (c>='0' && c<='9') || c=='_' || c=='~';
  }

  // how many digits of this base s begins with
  static __attribute__((noinline)) int digits(const char * s,int base){
    int n=0;
    for (;;++n){
      unsigned char c=s[n];
      int d=c-'0';
      if (d>9 && (d=(c|32)-'a'+10)<10) break;
      if (d<0 || d>=base) break;
    }
    return n;
  }

  // the length of an exponent, 0 if s does not begin with a whole one; ee: some keyboards
  static int exponent(const char * s){
    if ((*s|32)!='e') return 0;
    int n=1;
    if ((s[n]|32)=='e') ++n;
    if (s[n]=='+' || s[n]=='-') ++n;
    int d=digits(s+n,10);
    return d?n+d:0;
  }

  // the length of the number at s, 0 if there is none
  static __attribute__((noinline)) int number(const char * s){
    int m,n=0;
    if (*s=='#' || *s=='0'){ // 0x1f #x1f
      char c=s[1];
      if ((m=digits(s+2,c=='x'?16:c=='o'?8:(c=='b' && *s=='0')?2:0)))
	return m+2;
    }
    if (*s=='#'){ // #1fh #b11 #11b
      if ((m=digits(s+1,16)) && s[m+1]=='h') return m+2;
      if (s[1]=='b' && (m=digits(s+2,2))) return m+2;
      if ((m=digits(s+1,8)) && s[m+1]=='o') return m+2;
      if ((m=digits(s+1,2)) && s[m+1]=='b') return m+2;
      return 0;
    }
    n=digits(s,10);
    if (s[n]=='.' && (n || digits(s+1,10)))
      n += 1+digits(s+n+1,10);
    if (!n) return 0;
    return n+exponent(s+n);
  }

  // the value of a number, its text s of l characters is changed
  static __attribute__((noinline)) void number_value(char * s,int l,gen & g,GIAC_CONTEXT){
    char base=s[l-1];
    if (l>2 && s[1]!='x' && (base=='o' || base=='b' || base=='h')){ // #1fh -> #x1f
      memmove(s+2,s+1,l-2);
      s[1]=base=='h'?'x':base;
    }
    else {
      for (char * p=s;*p && *p!='x';++p){
	if ((*p|32)=='e' && (p[1]|32)=='e')
	  memmove(p,p+1,strlen(p));
      }
    }
    g=chartab2gen(s,contextptr);
  }

  static __attribute__((noinline)) void constant(int v,gen & g,int & token,GIAC_CONTEXT){
    switch (v){
    case C_LIST: g=_MAPLE_LIST; g.subtype=_INT_MAPLECONVERSION; break;
    case C_THETA: g=theta__IDNT_e; break;
    case C_I:
      if (!i_sqrt_minus1(contextptr)){
	g=i__IDNT_e;
	token=T_SYMBOL;
      }
      else
	g=cst_i;
      break;
    case C_PI: g=cst_pi; break;
    case C_EULER: g=cst_euler_gamma; break;
    case C_UINF: g=unsigned_inf; break;
    case C_PINF: g=plus_inf; break;
    case C_MINF: g=minus_inf; break;
    case C_UNDEF: g=undef; break;
    case C_ANS: g=symbolic(at_ans,0); break;
    case C_E: g=symbolic(at_exp,1); break;
    case C_DEG: g=angle_radian(contextptr)?cst_pi/180:gen(1);
    }
  }

  // reads on from after a " or ` to its end into res, returns the position after it (at the end of the text if there is none)
  static __attribute__((noinline)) int quoted(reader & r,int i,char quote,string & res){
    const context * contextptr=r.ctx;
    const char * s=r.text;
    for (char c;(c=s[i]);){
      ++i;
      if (c==quote){
	if (quote=='`' || s[i]!='"') // ("" is one ")
	  return i;
	++i;
      }
      else if (c=='\n')
	increment_lexer_line_number(contextptr);
      else if (c=='\\' && quote=='"' && s[i]){
	int n=digits(s+i,10);
	if (n){ // an octal code is read as 0, another number is left out
	  if (n<=3 && digits(s+i,8)==n)
	    res += char(0);
	  i += n;
	  continue;
	}
	c=s[i]; ++i;
	const char * p=strchr("n\nt\tr\rb\bf\f",c);
	if (p && !((p-"n\nt\tr\rb\bf\f")&1)) c=p[1];
      }
      res += c;
    }
    return i;
  }

  YY_BUFFER_STATE set_lexer_string(const std::string &s_orig,yyscan_t & scanner,GIAC_CONTEXT,int maxsize){
    index_status(contextptr)=0;
    opened_quote(contextptr)=0;
    lexer_line_number(contextptr)=1;
    first_error_line(contextptr)=0;
    spread_formula(contextptr)=0;
    string s; s.reserve(s_orig.size()+128);
    bool toolong=int(s_orig.size())>=(maxsize?maxsize:3000);
    int i=0,l=0;
    if (toolong)
      confirm("Parse_string_too_long","",true);
    else {
      // the rows of a matrix, [[1,2][3,4]] -> [[1,2],[3,4]]; elsewhere ][ is an entry: [5,6][1], a[1][2]
      l=s_orig.size();
      bool instring=false;
      unsigned lists=0; // a bit for each open bracket, 1: a list, 0: an index
      for (char last=0;i<l;++i){
	char c=s_orig[i];
	s += c;
	if (c=='"')
	  instring=!instring;
	else if (!instring && c=='[')
	  lists=2*lists+!(last && (name_char(last) || strchr(")]}'",last)));
	else if (!instring && c==']'){
	  int j=i+1;
	  while (j<l && s_orig[j]==' ') ++j;
	  if ((lists&3)==3 && j<l && s_orig[j]=='[')
	    s += (c=',');
	  lists/=2;
	}
	if (c!=' ') last=c;
      }
      instring=false;
      // stupid match of bracket then parenthesis
      int nb=0,np=0;
      l=s.size(); i=0;
      if (lexer_close_parenthesis(contextptr)){
	for (;i<l;++i){
	  if (!instring && i && s[i]=='/' && s[i-1]=='/'){
	    // skip comment until end of line
	    for (;i<l;++i){
	      if (s[i]==13)
		break;
	    }
	    continue;
	  }
	  if (!instring && i>=2 && ( (s[i-2]=='-' && s[i-1]=='-') || (s[i-2]=='+' && s[i-1]=='+') ) && (s[i]=='.'|| (s[i]>='0' && s[i]<='9')) ){
	    s[i-2]='+';
	    s[i-1]=' ';
	  }
	  if (!instring && i>=5 && !strncmp(&s[i-5],"(NULL",5))
	    s[i-4]=s[i-3]=s[i-2]=s[i-1]=' ';
	  if (!instring && s[i]==92){
	    i += 2;
	    if (i>=l)
	      break;
	  }
	  if (s[i]=='"' && (i==0 || s[i-1]!='\\'))
	    instring=!instring;
	  else if (!instring){
	    switch (s[i]){
	    case '(': ++np; break;
	    case ')': --np; break;
	    case '[': ++nb; break;
	    case ']': --nb; break;
	    }
	  }
	}
	if (nb<0)
	  LOGMSG << "Too many ]" << "\n";
	if (np<0)
	  LOGMSG << "Too many )" << "\n";
	while (np<0 && i>0 && s[i-1]==')'){
	  --i;
	  ++np;
	}
	while (nb<0 && i>0 && s[i-1]==']'){
	  --i;
	  ++nb;
	}
	if (i<int(s.size()))
	  s.resize(i);
	if (nb>0){
	  LOGMSG << "Warning adding " << nb << " ] at end of input" << "\n";
	  while (nb--) s += ']';
	}
	if (np>0){
	  LOGMSG << "Warning adding " << np << " ) at end of input" << "\n";
	  while (np--) s += ')';
	}
      }
      l=s.size();
      while (l && s[l-1]==' ')
	--l;
      // strings ending with :;
      while (l>=4 && s[l-1]==';' && s[l-2]==':'){
	// skip spaces before :;
	int m;
	for (m=l-3;m>0;--m){
	  if (s[m]!=' ')
	    break;
	}
	if (m<=1 || s[m]!=';')
	  break;
	if (s[m-1]==':')
	  l = m+1;
	else {
	  s[m]=':';
	  s[m+1]=';';
	  l=m+2;
	}
      }
    }
    // what is read: blanks around some signs, keyboard characters replaced (at most twice as long)
    reader * r=(reader *)malloc(sizeof(reader)+2*l+24);
    char * o=r->text;
    for (i=0;i<l;++i){
      char c=s[i],c1=i+1<l?s[i+1]:0,c2=i+2<l?s[i+2]:0;
      if (c=='\\' && c1=='\n'){
	++i;
	continue;
      }
      if (i && c=='\xc2' && c1!='\xb0')
	*o++=' ';
      if (i<l-3 && c=='\xef' && c1=='\x80' && c2=='\x80'){
	*o++='e';
	i += 2;
	continue;
      }
      if (i<l-3 && c=='\xe2'){
	bool sto=c1=='\x96' && (c2=='\xba' || c2=='\xb6'); // (no blank before)
	if (c1=='\x88'){
	  if (c2=='\x91' || c2=='\x8f'){
	    strcpy(o,c2=='\x91'?" SIGMA":" PI");
	    o += strlen(o);
	    i += 2;
	    continue;
	  }
	  if (i>1 && (s[i-1]|32)=='e'){ // 1e−3
	    *o++='-';
	    i += 2;
	    continue;
	  }
	  if (i>2 && s[i-1]==' ' && (s[i-2]|32)=='e'){
	    o[-1]='-';
	    i += 3;
	    continue;
	  }
	}
	if (sto || c1=='\x88' || c1=='\x89' || (c1=='\x86' && c2=='\x92')){
	  if (!sto) *o++=' ';
	  *o++=c; *o++=c1; *o++=c2; *o++=' ';
	  i += 2;
	  continue;
	}
      }
      if (c=='.' && i && i<l-1 && s[i-1]!=' ' && c1=='.'){
	*o++=' '; *o++='.';
	++i;
      }
      *o++=c;
    }
    strcpy(o," \n \xc3\xbf");
    if (toolong || o-r->text>=4096-5)
      strcpy(r->text,toolong?"1":"Parse_string_too_long");
    r->ctx=contextptr;
    r->pos=0;
    r->token=r->text;
    r->hold=r->text[0];
    scanner=r;
    currently_scanned(contextptr)=r->text; // (flowce-bench/reader/cmp compares it)
    return (YY_BUFFER_STATE) r;
  }

  int delete_lexer_string(YY_BUFFER_STATE & state,yyscan_t & scanner){
    free(scanner);
    return 1;
  }

#ifndef NO_NAMESPACE_GIAC
} // namespace giac
#endif // ndef NO_NAMESPACE_GIAC

using namespace giac;

const context * giac_yyget_extra(yyscan_t p){ return ((reader *)p)->ctx; }
char * giac_yyget_text(yyscan_t p){ return ((reader *)p)->token; }

int giac_yylex(YYSTYPE * yylval,yyscan_t p){
  reader & r=*(reader *)p;
  const context * contextptr=r.ctx;
  gen & g=*yylval;
  char * s=r.text+r.pos;
  *s=r.hold;
  int n; // the token's length
  const meaning * m=0;
  enum { SIGN,NAME,NUMBER } what=SIGN;
  for (;;){ // blanks and comments
    char c=*s;
    n=1;
    if (c=='\n' || (c=='/' && s[1]=='/') || (c==':' && s[1]=='/' && s[2]=='/')){
      char * e=strchr(s,'\n');
      if (!e) break;
      if (c!='\n') index_status(contextptr)=0;
      increment_lexer_line_number(contextptr);
      s=e+1;
      continue;
    }
    if (c!=' ' && c!='\t' && c!='\r' && c!='\\') break;
    ++s;
  }
  char c=*s;
  r.token=s;
  r.pos=s-r.text;
  r.hold=c;
  if (!c) return 0;
  if (c=='"' || c=='`'){
    string t;
    r.pos=quoted(r,r.pos+1,c,t);
    s=r.text+r.pos;
    r.hold=*s;
    *s=0;
    r.token=s;
    if (!r.hold) return 0; // no end (after an end comes at least the line's ÿ)
    --r.token;
    index_status(contextptr)=1;
    if (c=='`') return find_or_make_symbol(t,g,p,true,contextptr);
    g=string2gen(t,false);
    return T_STRING;
  }
  if (name_start(c)){
    what=NAME;
    while (name_char(s[n])) ++n;
    int with=n;
    if (s[n]=='[' || (n==4 && !strncmp(s,"list(",5))) ++with;
    if (n==3 && !strncmp(s,"not in",6)) with=6;
    if (with!=n){
      char h=s[with];
      s[with]=0;
      m=find_word(s);
      s[with]=h;
      if (m) n=with;
    }
  }
  else if ((n=number(s)))
    what=NUMBER;
  else {
    n=1;
    if (c=='=' && s!=r.text && s[-1] && strchr("+-*/^%&|=",s[-1])) // a+=b is wrong, not a+(=b)
      ;
    else if (const word_t * t=find_sign(s)){
      m=&t->m;
      n=strlen(t->s);
    }
  }
  r.pos += n;
  r.hold=s[n];
  s[n]=0;
  if (what==NUMBER){
    index_status(contextptr)=1;
    number_value(s,n,g,contextptr);
    return T_NUMBER;
  }
  if (what==NAME && !m && !(m=find_word(s))){
    index_status(contextptr)=1;
    int res=find_or_make_symbol(s,g,p,true,contextptr);
    if (res==T_NUMBER)
      g=g(string2gen(unlocalize(s),false),contextptr);
    return res;
  }
  if (m && what==NAME && (r.hold=='(' || (r.hold==' ' && s[n+1+strspn(s+n+1," ")]=='(')) && !index_status(contextptr) && (m->token==T_AND_OP || m->token==T_MOD)){ // and(a,b), mod(7,3)
    g=gen(m->token==T_MOD?at_irem:m->f,2);
    return T_UNARY_OP;
  }
  if (m){
    int token=m->token,after=m->how&3;
    if (token==T_DEUXPOINTS && spread_formula(contextptr)) return token;
    if (token==T_EQUAL) spread_formula(contextptr)=!index_status(contextptr);
    if (after<2) index_status(contextptr)=after;
    switch (m->how&12){
    case FUNC: g=gen(m->f,m->v); break;
    case INT: g=int(m->v); break;
    case CST: constant(m->v,g,token,contextptr);
    }
    return token;
  }
  int & after=index_status(contextptr),& quote=opened_quote(contextptr);
  switch (c){
  case '[':
    if (after){
      after=0;
      return T_INDEX_BEGIN;
    }
    g=0;
    return T_VECT_DISPATCH;
  case '!':
    if (after){
      g=gen(at_factorial);
      return T_FACTORIAL;
    }
    g=gen(at_not,1);
    return T_NOT;
  case '?':
    return after?T_INTERROGATION:T_HELP;
  case '_':
    quote |= 2;
    return T_UNIT;
  case '\'':
    if (quote & 1){
      quote &= ~1;
      return T_QUOTE;
    }
    if (after)
      return T_PRIME;
    quote |= 1;
    return T_QUOTE;
  }
  return T_WRONG;
}
#endif // FLOWCE_READER
