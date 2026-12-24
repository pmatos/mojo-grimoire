import MojoGrimoire.Core.Foreign
import MojoGrimoire.Parse.Library

/-!
The library's type for the number of the last error of a C function, `ErrNo`,
and the functions that give and set it, in the language itself (#2086).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The names of the errors 1, 2 and so on, with `-` for a number that has none. -/
def errorWords : String :=
  "EPERM ENOENT ESRCH EINTR EIO ENXIO E2BIG ENOEXEC EBADF ECHILD EAGAIN ENOMEM EACCES EFAULT ENOTBLK EBUSY \
    EEXIST EXDEV ENODEV ENOTDIR EISDIR EINVAL ENFILE EMFILE ENOTTY ETXTBSY EFBIG ENOSPC ESPIPE EROFS EMLINK \
    EPIPE EDOM ERANGE EDEADLK ENAMETOOLONG ENOLCK ENOSYS ENOTEMPTY ELOOP - ENOMSG EIDRM ECHRNG EL2NSYNC EL3HLT \
    EL3RST ELNRNG EUNATCH ENOCSI EL2HLT EBADE EBADR EXFULL ENOANO EBADRQC EBADSLT - EBFONT ENOSTR ENODATA ETIME \
    ENOSR ENONET ENOPKG EREMOTE ENOLINK EADV ESRMNT ECOMM EPROTO EMULTIHOP EDOTDOT EBADMSG EOVERFLOW ENOTUNIQ \
    EBADFD EREMCHG ELIBACC ELIBBAD ELIBSCN ELIBMAX ELIBEXEC EILSEQ ERESTART ESTRPIPE EUSERS ENOTSOCK \
    EDESTADDRREQ EMSGSIZE EPROTOTYPE ENOPROTOOPT EPROTONOSUPPORT ESOCKTNOSUPPORT EOPNOTSUPP EPFNOSUPPORT \
    EAFNOSUPPORT EADDRINUSE EADDRNOTAVAIL ENETDOWN ENETUNREACH ENETRESET ECONNABORTED ECONNRESET ENOBUFS EISCONN \
    ENOTCONN ESHUTDOWN ETOOMANYREFS ETIMEDOUT ECONNREFUSED EHOSTDOWN EHOSTUNREACH EALREADY EINPROGRESS ESTALE \
    EUCLEAN ENOTNAM ENAVAIL EISNAM EREMOTEIO EDQUOT ENOMEDIUM EMEDIUMTYPE ECANCELED ENOKEY EKEYEXPIRED \
    EKEYREVOKED EKEYREJECTED EOWNERDEAD ENOTRECOVERABLE ERFKILL EHWPOISON"

/-- The constants of `ErrNo` with their numbers. -/
def errorConstants : List (Name × Nat) :=
  ("SUCCESS", 0) :: ("EWOULDBLOCK", 11) :: ("EDEADLOCK", 35) ::
    ((errorWords.splitOn " ").zipIdx 1).filter fun (x, _) => x != "-"

/-- The number of an error, which prints as its message. -/
def errorSource : String := "
struct ErrNo(ImplicitlyCopyable, Movable, Writable, Equatable):
    var value: Int32

    def __init__(out self, value: Int32):
        self.value = value

    def __init__(out self, value: Int):
        self.value = Int32(value)

    def __eq__(self, other: Self) -> Bool:
        return self.value == other.value

    def __ne__(self, other: Self) -> Bool:
        return self.value != other.value

    def write_to(self, mut writer: Some[Writer]):
        writer.write(_errorMessage(self.value))

    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(\"ErrNo(value=Int32(\", self.value, \"))\")
"

/-- The functions that give and set the number of the last error. -/
def errorSources : List (Name × String) := [
  ("get_errno", "
def get_errno() -> ErrNo:
    return ErrNo(_errorNumber())
"),
  ("set_errno", "
def set_errno(errno: ErrNo):
    _setErrorNumber(errno.value)
")]

/-- The place `p` with the value of the constant of `ErrNo` that it starts with,
if it starts with one. -/
def bindErrorPlace : Place → Place
  | .field (.var "ErrNo") x => match errorConstants.lookup x with
    | some n => .deref "$refOutput" (.call "ErrNo" [.int n])
    | none => .field (.var "ErrNo") x
  | .field p x => .field (bindErrorPlace p) x
  | p => p

/-- The value of the constant of `ErrNo` that `e` is or reads a part of, if it
does. -/
def bindError (e : Expr) : Expr :=
  match e with
  | .place p => match bindErrorPlace p with
    | .deref "$refOutput" e => e
    | p => .place p
  | .method p m args => .method (bindErrorPlace p) m args
  | e => e

end MojoGrimoire.Parse
