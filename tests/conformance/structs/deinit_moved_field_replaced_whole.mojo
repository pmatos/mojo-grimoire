@fieldwise_init
struct W(ImplicitlyCopyable):
    var i: Int

    def __deinit__(deinit self):
        print(self.i)

@fieldwise_init
struct Pair:
    var a: W
    var b: W

    def __deinit__(deinit self):
        _ = take(self.a^)
        self.a = W(2)

def take(var w: W) -> Int:
    return w.i

def main():
    _ = Pair(W(1), W(3))
