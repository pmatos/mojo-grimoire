@fieldwise_init
struct C(ImplicitlyCopyable, Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del C", self.n)

def main():
    var d = C(2)
    var q: List[C] = [d, d^]
    print(len(q))
    print("after")
