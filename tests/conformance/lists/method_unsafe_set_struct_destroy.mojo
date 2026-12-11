@fieldwise_init
struct S(Movable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def main():
    var xs: List[S] = [S(1), S(2)]
    xs.unsafe_set(0, S(7))
    print("after", xs[0].v, xs[1].v)
