@fieldwise_init
struct S(Movable):
    var x: Int
    def __del__(deinit self):
        print("del", self.x)

def mk(x: Int) -> S:
    print("mk", x)
    return S(x)

def idx(i: Int) -> Int:
    print("idx", i)
    return i

def main():
    var xs: List[S] = []
    xs.insert(idx(0), mk(1))
    xs.insert(idx(xs.__len__()), mk(2))
    print("end", xs[1].x)
