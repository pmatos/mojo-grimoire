@fieldwise_init
struct S(Movable):
    var v: Int

    def __del__(deinit self):
        print("del", self.v)


def main():
    var xs: List[S] = [S(1)]
    var ys: List[S] = [S(2), S(3)]
    xs.extend(ys^)
    print(len(xs), xs[1].v, xs[2].v)
