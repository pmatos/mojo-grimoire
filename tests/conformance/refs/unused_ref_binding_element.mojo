@fieldwise_init
struct S(ImplicitlyCopyable):
    var id: Int
    def __deinit__(deinit self):
        print("del", self.id)

def idx() -> Int:
    print("idx")
    return 0

def main():
    var xs: List[S] = [S(5)]
    print("mid")
    ref r = xs[idx()]
    print("end")
