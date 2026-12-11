@fieldwise_init
struct S(Movable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def mk(v: Int) -> S:
    print("mk", v)
    return S(v)

def main():
    var xs: List[S] = [S(1), S(2)]
    xs.unsafe_set(1, mk(7))
    print("after")
