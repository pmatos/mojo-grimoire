@fieldwise_init
struct S(Copyable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def main():
    var xs: List[S] = [S(1), S(2), S(3)]
    xs.resize(1, S(9))
    print("mid", len(xs))
    xs.resize(3, S(8))
    print("after", len(xs), xs[1].v, xs[2].v)
