def f(s: String):
    print(s)

def h(mut s: String):
    s += "!"

def k(var s: String) -> String:
    return s^

def r() -> String:
    return "r"

def f2() -> String:
    return String("zz")

@fieldwise_init
struct W(Copyable):
    var t: String

def main() raises:
    var c = "ab".copy()
    var xs: List[String] = [c]
    print(xs[0])
