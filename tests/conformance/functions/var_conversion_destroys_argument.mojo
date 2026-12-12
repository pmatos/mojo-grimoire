struct S(Movable):
    var v: Int
    def __init__(out self, v: Int):
        self.v = v
    def __deinit__(deinit self):
        print("del", self.v)

def r(x: S):
    print("r", x.v)

def m(x: S) -> Int:
    return x.v

def main():
    var g: def(var S) thin -> None = r
    var a = S(1)
    print("before")
    g(a^)
    print("after")
    g(S(2))
    var b = S(3)
    var h: def(mut S) thin -> Int = m
    print(h(b))
    print("end")
