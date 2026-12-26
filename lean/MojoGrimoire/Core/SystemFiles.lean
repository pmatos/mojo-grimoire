import MojoGrimoire.Core.Directories

/-!
What a program asks about files through C, how `fopen` opens one, and the
messages of the errors of the system (#2086).
-/

namespace MojoGrimoire.Core

/-- Whether `path` leads to something. -/
def System.isThere (s : System) (path : String) : Answer (Unit × System) :=
  match s.resolve path with
  | .failed e => .failed e
  | .outside what => .outside what
  | .done p => match s.entry p with
    | .missing | .link _ => .failed .noSuchFile
    | .file _ => if path.endsWith "/" then .failed .notADirectory else .done ((), s)
    | .directory | .device _ => .done ((), s)

/-- How `fopen` opens a file for the mode `mode`, if it is one: `r`, `w` or `a`,
and after it `+` for reading and writing, and `b`, which changes nothing. -/
def openModeOf (mode : String) : Option OpenMode :=
  let both := (mode.drop 1).contains '+'
  if !(mode.drop 1).all fun c => c == '+' || c == 'b' then none else
  match mode.toList.head? with
  | some 'r' => some { reads := true, writes := both }
  | some 'w' => some { reads := both, writes := true, creates := true, truncates := true }
  | some 'a' => some { reads := both, writes := true, creates := true, appends := true }
  | _ => none

/-- The messages of the errors with the numbers from 0 on. No error has the
number 41 or 58. -/
def errorMessages : Array String := #[
  "Success", "Operation not permitted", "No such file or directory", "No such process",
  "Interrupted system call", "Input/output error", "No such device or address", "Argument list too long",
  "Exec format error", "Bad file descriptor", "No child processes", "Resource temporarily unavailable",
  "Cannot allocate memory", "Permission denied", "Bad address", "Block device required",
  "Device or resource busy", "File exists", "Invalid cross-device link", "No such device", "Not a directory",
  "Is a directory", "Invalid argument", "Too many open files in system", "Too many open files",
  "Inappropriate ioctl for device", "Text file busy", "File too large", "No space left on device",
  "Illegal seek", "Read-only file system", "Too many links", "Broken pipe", "Numerical argument out of domain",
  "Numerical result out of range", "Resource deadlock avoided", "File name too long", "No locks available",
  "Function not implemented", "Directory not empty", "Too many levels of symbolic links", "",
  "No message of desired type", "Identifier removed", "Channel number out of range",
  "Level 2 not synchronized", "Level 3 halted", "Level 3 reset", "Link number out of range",
  "Protocol driver not attached", "No CSI structure available", "Level 2 halted", "Invalid exchange",
  "Invalid request descriptor", "Exchange full", "No anode", "Invalid request code", "Invalid slot", "",
  "Bad font file format", "Device not a stream", "No data available", "Timer expired",
  "Out of streams resources", "Machine is not on the network", "Package not installed", "Object is remote",
  "Link has been severed", "Advertise error", "Srmount error", "Communication error on send", "Protocol error",
  "Multihop attempted", "RFS specific error", "Bad message", "Value too large for defined data type",
  "Name not unique on network", "File descriptor in bad state", "Remote address changed",
  "Can not access a needed shared library", "Accessing a corrupted shared library",
  ".lib section in a.out corrupted", "Attempting to link in too many shared libraries",
  "Cannot exec a shared library directly", "Invalid or incomplete multibyte or wide character",
  "Interrupted system call should be restarted", "Streams pipe error", "Too many users",
  "Socket operation on non-socket", "Destination address required", "Message too long",
  "Protocol wrong type for socket", "Protocol not available", "Protocol not supported",
  "Socket type not supported", "Operation not supported", "Protocol family not supported",
  "Address family not supported by protocol", "Address already in use", "Cannot assign requested address",
  "Network is down", "Network is unreachable", "Network dropped connection on reset",
  "Software caused connection abort", "Connection reset by peer", "No buffer space available",
  "Transport endpoint is already connected", "Transport endpoint is not connected",
  "Cannot send after transport endpoint shutdown", "Too many references: cannot splice",
  "Connection timed out", "Connection refused", "Host is down", "No route to host",
  "Operation already in progress", "Operation now in progress", "Stale file handle",
  "Structure needs cleaning", "Not a XENIX named type file", "No XENIX semaphores available",
  "Is a named type file", "Remote I/O error", "Disk quota exceeded", "No medium found", "Wrong medium type",
  "Operation canceled", "Required key not available", "Key has expired", "Key has been revoked",
  "Key was rejected by service", "Owner died", "State not recoverable",
  "Operation not possible due to RF-kill", "Memory page has hardware error"]

/-- What the system calls the error with the number `n`. -/
def errorMessage (n : Int) : String :=
  let found := if n < 0 then none else errorMessages[n.toNat]?.filter (!·.isEmpty)
  found.getD s!"Unknown error {n}"

end MojoGrimoire.Core
