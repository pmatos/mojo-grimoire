@fieldwise_init
struct S(ImplicitlyCopyable):
    var id: Int
    def __deinit__(deinit self):
        print("del", self.id)

def f(var p: S):
    print("in")
    ref r = p
    print("after")

def main():
    f(S(2))
