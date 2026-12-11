@fieldwise_init
struct S(Copyable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def main():
    var xs: List[S] = [S(1), S(2)]
    xs.resize(2, S(9))
    print("after", len(xs))
