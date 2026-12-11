@fieldwise_init
struct S(ImplicitlyCopyable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def main():
    var xs: List[S] = [S(1), S(2)]
    _ = xs.unsafe_get([0])
    xs.unsafe_get([1])
    print("end")
