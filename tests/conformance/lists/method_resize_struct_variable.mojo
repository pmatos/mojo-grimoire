@fieldwise_init
struct S(Copyable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def main():
    var xs: List[S] = [S(1)]
    var s = S(5)
    xs.resize(3, s)
    print("after", len(xs), s.v)
