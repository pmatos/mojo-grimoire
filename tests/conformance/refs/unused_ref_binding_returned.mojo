@fieldwise_init
struct S(ImplicitlyCopyable):
    var id: Int
    def __deinit__(deinit self):
        print("del", self.id)

def same(ref x: S) -> ref[x] S:
    print("same")
    return x

def main():
    var v = S(2)
    print("mid")
    ref r = same(v)
    ref t = same(S(1))
    print("end")
