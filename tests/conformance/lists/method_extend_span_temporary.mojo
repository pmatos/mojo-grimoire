@fieldwise_init
struct S(Copyable):
    var v: Int

    def __del__(deinit self):
        print("del", self.v)


def make() -> Array[S, 2]:
    return [S(2), S(3)]


def main():
    var xs: List[S] = [S(1)]
    xs.extend(make())
    print("after", len(xs), xs[1].v)
