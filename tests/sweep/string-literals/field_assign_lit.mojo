def f(s: String) -> String:
    return s + "!"
def g(n: Int) -> Int:
    return n
def h(mut s: String):
    s += "!"
def k(var s: String) -> String:
    s += "?"
    return s^
def r() -> String:
    return "ret"
@fieldwise_init
struct W(Copyable):
    var t: String

def main():
    var w = W(String(1))
    w.t = "q"
    print(w.t)
