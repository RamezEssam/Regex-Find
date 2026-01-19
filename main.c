/*
 * Regular expression implementation.
 * Supports only ( | ) * + ?.
 * Compiles to NFA and then simulates NFA
 * using Thompson's algorithm.
 *
 * See also http://swtch.com/~rsc/regexp/ and
 * Thompson, Ken.  Regular Expression Search Algorithm,
 * Communications of the ACM 11(6) (June 1968), pp. 419-422.
 * 
 * Copyright (c) 2007 Russ Cox.
 * Can be distributed under the MIT license, see bottom of file.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <dirent.h>
#include <ctype.h>
 
#define TOKEN_OPEN_PAREN '('
#define TOKEN_CLOSE_PAREN ')'
#define TOKEN_ALTER '|'
#define TOKEN_STAR '*'
#define TOKEN_PLUS '+'
#define TOKEN_OPT '?'
#define TOKEN_ESCAPE '\\'



enum {
	CONCAT = 1,
	Any    = 2,	
    Match  = 256,
    Split  = 257,
};

/*
 * Convert infix regexp re to postfix notation.
 * Insert . as explicit concatenation operator.
 * Cheesy parser, return static buffer.
 */
char* re2post(char *re)
{
    int nalt, natom;
    static char buf[8000];
    char *dst;
    struct {
        int nalt;
        int natom;
    } paren[100], *p;

    p = paren;
    dst = buf;
    nalt = 0;
    natom = 0;
    int escape_mode = 0;

    if (strlen(re) >= sizeof buf / 2)
        return NULL;

    for (; *re; re++) {

        /* ---- ESCAPED CHARACTER ---- */
        if (escape_mode) {
            if (natom > 1) { --natom; *dst++ = CONCAT; }
            *dst++ = *re; // literal character
            natom++;
            escape_mode = 0;
            continue;
        }

        if (*re == TOKEN_ESCAPE) {
            escape_mode = 1;
            continue;
        }

        /* ---- HANDLE UNESCAPED DOT AS WILDCARD ---- */
        if (*re == '.') {
            if (natom > 1) { --natom; *dst++ = CONCAT; }
            *dst++ = Any;  // unescaped dot = wildcard
            natom++;
            continue;
        }

        switch (*re) {
            case TOKEN_OPEN_PAREN:
                if (natom > 1) { --natom; *dst++ = CONCAT; }
                if (p >= paren + 100) return NULL;
                p->nalt = nalt;
                p->natom = natom;
                p++;
                nalt = 0;
                natom = 0;
                break;

            case TOKEN_ALTER:
                if (natom == 0) return NULL;
                while (--natom > 0) *dst++ = CONCAT;
                nalt++;
                break;

            case TOKEN_CLOSE_PAREN:
                if (p == paren) return NULL;
                if (natom == 0) return NULL;
                while (--natom > 0) *dst++ = CONCAT;
                for (; nalt > 0; nalt--) *dst++ = TOKEN_ALTER;
                --p;
                nalt = p->nalt;
                natom = p->natom;
                natom++;
                break;

            case TOKEN_STAR:
            case TOKEN_PLUS:
            case TOKEN_OPT:
                if (natom == 0) return NULL;
                *dst++ = *re;
                break;

            default:
                if (natom > 1) { --natom; *dst++ = CONCAT; }
                *dst++ = *re;
                natom++;
                break;
        }
    }

    if (p != paren) return NULL;

    while (--natom > 0) *dst++ = CONCAT;
    for (; nalt > 0; nalt--) *dst++ = TOKEN_ALTER;
    *dst = 0;
    return buf;
}



/*
 * Represents an NFA state plus zero or one or two arrows exiting.
 * if c == Match, no arrows out; matching state.
 * If c == Split, unlabeled arrows to out and out1 (if != NULL).
 * If c < 256, labeled arrow with character c to out.
 */
typedef struct State State;
struct State
{
	int c;
	State *out;
	State *out1;
	int lastlist;
};
State matchstate = { Match, NULL, NULL, 0 };	/* matching state */
int nstate;

/* Allocate and initialize State */
State*
state(int c, State *out, State *out1)
{
	State *s;
	
	nstate++;
	s = malloc(sizeof *s);
	s->lastlist = 0;
	s->c = c;
	s->out = out;
	s->out1 = out1;
	return s;
}

/*
 * A partially built NFA without the matching state filled in.
 * Frag.start points at the start state.
 * Frag.out is a list of places that need to be set to the
 * next state for this fragment.
 */
typedef struct Frag Frag;
typedef union Ptrlist Ptrlist;
struct Frag
{
	State *start;
	Ptrlist *out;
};

/* Initialize Frag struct. */
Frag
frag(State *start, Ptrlist *out)
{
	Frag n = { start, out };
	return n;
}

/*
 * Since the out pointers in the list are always 
 * uninitialized, we use the pointers themselves
 * as storage for the Ptrlists.
 */
union Ptrlist
{
	Ptrlist *next;
	State *s;
};

/* Create singleton list containing just outp. */
Ptrlist*
list1(State **outp)
{
	Ptrlist *l;
	
	l = (Ptrlist*)outp;
	l->next = NULL;
	return l;
}

/* Patch the list of states at out to point to start. */
void
patch(Ptrlist *l, State *s)
{
	Ptrlist *next;
	
	for(; l; l=next){
		next = l->next;
		l->s = s;
	}
}

/* Join the two lists l1 and l2, returning the combination. */
Ptrlist*
append(Ptrlist *l1, Ptrlist *l2)
{
	Ptrlist *oldl1;
	
	oldl1 = l1;
	while(l1->next)
		l1 = l1->next;
	l1->next = l2;
	return oldl1;
}

/*
 * Convert postfix regular expression to NFA.
 * Return start state.
 */
State*
post2nfa(char *postfix)
{
	char *p;
	Frag stack[1000], *stackp, e1, e2, e;
	State *s = {0};

	if(postfix == NULL)
		return NULL;

	#define push(s) *stackp++ = s
	#define pop() *--stackp

	stackp = stack;
	for(p=postfix; *p; p++){
		switch(*p){
		default:
			if (*p == Any)
			{
				// treat '.' as wildcard
				s = state(Any, NULL, NULL);
			} 
			else 
			{
				s = state(*p, NULL, NULL);
			}
			push(frag(s, list1(&s->out)));
			break;		
		case CONCAT:
			e2 = pop();
			e1 = pop();
			patch(e1.out, e2.start);
			push(frag(e1.start, e2.out));
			break;			
		case TOKEN_ALTER:	/* alternate */
			e2 = pop();
			e1 = pop();
			s = state(Split, e1.start, e2.start);
			push(frag(s, append(e1.out, e2.out)));
			break;
		case TOKEN_OPT:	/* zero or one */
			e = pop();
			s = state(Split, e.start, NULL);
			push(frag(s, append(e.out, list1(&s->out1))));
			break;	
		case TOKEN_STAR:	/* zero or more */
			e = pop();
			s = state(Split, e.start, NULL);
			patch(e.out, s);
			push(frag(s, list1(&s->out1)));
			break;
		case TOKEN_PLUS:	/* one or more */
			e = pop();
			s = state(Split, e.start, NULL);
			patch(e.out, s);
			push(frag(e.start, list1(&s->out1)));
			break;

		}
	}

	e = pop();
	if(stackp != stack)
		return NULL;

	patch(e.out, &matchstate);
	return e.start;
#undef pop
#undef push
}

typedef struct List List;
struct List
{
	State **s;
	int n;
};
List l1, l2;
static int listid;

void addstate(List*, State*);
void step(List*, int, List*);

/* Compute initial state list */
List*
startlist(State *start, List *l)
{
	l->n = 0;
	listid++;
	addstate(l, start);
	return l;
}

/* Check whether state list contains a match. */
int
ismatch(List *l)
{
	int i;

	for(i=0; i<l->n; i++)
		if(l->s[i] == &matchstate)
			return 1;
	return 0;
}

/* Add s to l, following unlabeled arrows. */
void
addstate(List *l, State *s)
{
	if(s == NULL || s->lastlist == listid)
		return;
	s->lastlist = listid;
	if(s->c == Split){
		/* follow unlabeled arrows */
		addstate(l, s->out);
		addstate(l, s->out1);
		return;
	}
	l->s[l->n++] = s;
}

/*
 * Step the NFA from the states in clist
 * past the character c,
 * to create next NFA state set nlist.
 */
void
step(List *clist, int c, List *nlist)
{
	int i;
	State *s;

	listid++;
	nlist->n = 0;
	for(i=0; i<clist->n; i++){
		s = clist->s[i];
		if(s->c == c || s->c == Any)
			addstate(nlist, s->out);
	}
}

/* Run NFA to determine whether it matches s. */
int
match(State *start, char *s)
{
	int c;
	List *clist, *nlist, *t;

	clist = startlist(start, &l1);
	nlist = &l2;
	for(; *s; s++){
		c = *s & 0xFF;
		step(clist, c, nlist);
		t = clist; clist = nlist; nlist = t;	/* swap clist, nlist */
	}
	return ismatch(clist);
}


State* regex_init(char *re)
{
	char *post;
	State *start;
	post = re2post(re);
	if(post == NULL) return NULL;

	start = post2nfa(post);
	if(start == NULL) return NULL;
	
	l1.s = malloc(nstate*sizeof l1.s[0]);
	l2.s = malloc(nstate*sizeof l2.s[0]);
	
	return start;
}

int regex_match(State *matcher, char *input)
{
	if(match(matcher, input))
		return 1;
	return 0;
}

void to_lowercase(char *s) {
    for (; *s; ++s) {
        *s = (char)tolower((unsigned char)*s);
    }
}

#ifdef WIN32
#include <windows.h>
int match_files(const char *path, State *matcher, int case_insensitive)
{
    WIN32_FIND_DATA fd;
    char search[MAX_PATH];
    snprintf(search, sizeof(search), "%s\\*", path);

    HANDLE h = FindFirstFile(search, &fd);
    if (h == INVALID_HANDLE_VALUE) return 1;

    do {
        if (strcmp(fd.cFileName, ".") == 0 || strcmp(fd.cFileName, "..") == 0)
            continue;

        char full[MAX_PATH];
        snprintf(full, sizeof(full), "%s\\%s", path, fd.cFileName);

        if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY)
		{
            match_files(full, matcher, case_insensitive);
		}
        else
		{
			if(case_insensitive) to_lowercase(fd.cFileName);
			if(regex_match(matcher, fd.cFileName))
			{
				printf("%s\\%s\n", path, fd.cFileName);
			}
		}
    } while (FindNextFile(h, &fd));

    FindClose(h);
	return 0;
}

#else
int match_files(const char *path, State *matcher, int case_insensitive)
{
    DIR *dir = opendir(path);
    if (!dir) return 1;

    struct dirent *entry;
    char fullpath[4096];

    while ((entry = readdir(dir)) != NULL) {
        // Skip . and ..
        if (strcmp(entry->d_name, ".") == 0 ||
            strcmp(entry->d_name, "..") == 0)
            continue;

        snprintf(fullpath, sizeof(fullpath), "%s/%s", path, entry->d_name);

        struct stat st;
        if (stat(fullpath, &st) == -1)
            continue;

        if (S_ISDIR(st.st_mode)) 
		{
            // Recurse into subdirectory
            match_files(fullpath, matcher, case_insensitive);
        } else if (S_ISREG(st.st_mode)) 
		{
			if(case_insensitive) to_lowercase(entry->d_name);
			
			if(regex_match(matcher, entry->d_name))
			{
				printf("%s\\%s\n", path, entry->d_name);
			}
        }
    }

    closedir(dir);
	return 0;
}
#endif



int
main(int argc, char **argv)
{
	
	int case_insensitive = 0;
	
	if(argc < 3)
	{
		fprintf(stderr, "usage: regex <regexp>  <folder-to-search> [-i]\n");
		return 1;
	}
	

	
	if(argc == 4) 
	{
		if(strcmp(argv[3], "-i") != 0)
		{
			fprintf(stderr, "usage: regex <regexp> <folder-to-search> [-i]\n");
			return 1;
		}
		
		to_lowercase(argv[1]);
		case_insensitive = 1;
		
	}
	
	State *matcher = regex_init(argv[1]);
	if(matcher == NULL)
	{
		fprintf(stderr, "bad regexp %s\n", argv[1]);
		return 1;
	}
	
	int res = match_files(argv[2], matcher, case_insensitive);
	
	return res;
	
}

/*
 * Permission is hereby granted, free of charge, to any person
 * obtaining a copy of this software and associated
 * documentation files (the "Software"), to deal in the
 * Software without restriction, including without limitation
 * the rights to use, copy, modify, merge, publish, distribute,
 * sublicense, and/or sell copies of the Software, and to
 * permit persons to whom the Software is furnished to do so,
 * subject to the following conditions:
 * 
 * The above copyright notice and this permission notice shall
 * be included in all copies or substantial portions of the
 * Software.
 * 
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY
 * KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE
 * WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
 * PURPOSE AND NONINFRINGEMENT.  IN NO EVENT SHALL THE AUTHORS
 * OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR
 * OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
 * OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE
 * SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
 */