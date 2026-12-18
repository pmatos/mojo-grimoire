# Quoted literals in expressions (#238): a stored literal is a String,
# operators and shared methods, and a literal as a receiver.
def greet(name: String) -> String:
    return "hi " + name


def main():
    var s = "ab"
    s += "c"
    ref r = "xy"
    r += "z"
    var xs: List[String] = ["a", "b"]
    xs.append("c")
    print(s, r, len(xs), xs[2])
    print("ab" + "cd", "a" < "b", "b" == "b", "ab".upper(), ("a" + s).lower())
    print("" or "b", "a" and "", not "", greet("you"))
    print(Bool("x"), "abc".startswith("ab"), "abc".byte_length())
    var c = "kept".copy()
    print(c, c + "!")
