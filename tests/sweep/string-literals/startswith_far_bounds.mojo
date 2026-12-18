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
    print("abc".startswith("b", 9), "abc".endswith("c", -9, 99), "abc".startswith("", 3))
