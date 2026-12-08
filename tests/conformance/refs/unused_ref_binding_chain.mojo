@fieldwise_init
struct S(ImplicitlyCopyable):
    var id: Int
    def __deinit__(deinit self):
        print("del", self.id)

def main():
    var v = S(2)
    print("mid")
    ref r = v
    ref s = r
    print("end")
