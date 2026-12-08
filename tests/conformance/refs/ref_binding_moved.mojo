@fieldwise_init
struct S(ImplicitlyCopyable):
    var id: Int
    def __deinit__(deinit self):
        print("del", self.id)

def take(var x: S):
    print("take")

def main():
    var v = S(1)
    take(v^)
    ref r = v
    print("end")
