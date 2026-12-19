struct U(Movable):
    var a: Int
    def __init__(out self):
        self.a = 1
    def __getitem__(self, k: String) -> Int:
        print("get", k)
        return self.a
    def __setitem__(mut self, k: String, v: Int):
        print("set", k, v)
        self.a = v

def inc(mut a: Int):
    a += 1
    print("inc", a)

def main():
    var u = U()
    var s = String("ab")
    inc(u["lit"])
    print("end", u.a, s)
