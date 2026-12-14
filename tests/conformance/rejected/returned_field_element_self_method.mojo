@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]
    def get(ref self) -> ref [self] List[Int]:
        return self.x

def main():
    var w = W([1])
    ref r = w.get()[0]
    w = W([5])
    print(r)
