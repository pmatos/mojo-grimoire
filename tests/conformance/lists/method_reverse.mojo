@fieldwise_init
struct S(Movable):
    var x: Int

    def __del__(deinit self):
        print("del", self.x)

def main():
    var xs: List[Int] = [1, 2, 3]
    xs.reverse()
    print(xs[0], xs[1], xs[2])
    var es: List[Int] = []
    es.reverse()
    print(len(es))
    var ss: List[S] = [S(1), S(2), S(3)]
    ss.reverse()
    print("after", ss[0].x)
