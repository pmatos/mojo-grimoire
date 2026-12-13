@fieldwise_init
struct S(Copyable):
    var v: Int

    def __del__(deinit self):
        print("del", self.v)


def main():
    var xs: List[S] = [S(1)]
    var a = [S(2), S(3)]
    xs.extend(a)
    print(len(xs), xs[1].v, a[0].v)
