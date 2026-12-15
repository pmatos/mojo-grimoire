@fieldwise_init
struct S(Movable):
    var v: Int
    var w: Int
    def __del__(deinit self):
        print("del S", self.v)

def rd(x: Int) -> Int:
    print("rd", x)
    return x + 100

def mk(var s: S) -> List[List[Int]]:
    return [[s.v], [rd(s.w)]]

def main():
    print(mk(S(1, 2)))
