@fieldwise_init
struct S(Movable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def main():
    var xs: List[S] = [S(1), S(2), S(3), S(4)]
    xs.shrink(1)
    print("after", len(xs))
