@fieldwise_init
struct S(ImplicitlyCopyable):
    var id: Int
    def __deinit__(deinit self):
        print("del", self.id)

def main():
    var xs: List[S] = [S(1)]
    ref r = xs[0]
    xs.append(S(2))
    ref s = r
    print("end")
