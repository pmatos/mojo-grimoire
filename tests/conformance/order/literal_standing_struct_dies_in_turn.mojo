@fieldwise_init
struct S(Movable):
    var v: Int
    var w: Int
    def __del__(deinit self):
        print("del S", self.v)

def rd(x: Int) -> Int:
    print("rd", x)
    return x + 100

def main():
    var s = S(10, 20)
    var q: List[List[Int]] = [[s.v], [rd(s.w)]]
    print(q)
