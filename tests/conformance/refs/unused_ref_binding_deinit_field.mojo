@fieldwise_init
struct S(ImplicitlyCopyable):
    var id: Int
    def __deinit__(deinit self):
        print("del", self.id)

@fieldwise_init
struct T(ImplicitlyCopyable):
    var s: S
    def __deinit__(deinit self):
        print("delT", self.s.id)
        print("in")
        ref r = self.s
        print("after")

def main():
    var t = T(S(2))
    print("end")
