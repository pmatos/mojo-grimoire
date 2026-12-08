@fieldwise_init
struct Res(ImplicitlyCopyable):
    var id: Int
    def __deinit__(deinit self):
        print("drop", self.id)

@fieldwise_init
struct Pair(ImplicitlyCopyable):
    var a: Res
    var k: Int
    def __deinit__(deinit self):
        print("dropP", self.k)

def main():
    var a = Pair(Res(1), 7)
    print("mid")
    ref r = a^.k
    print("end")
