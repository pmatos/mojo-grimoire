@fieldwise_init
struct S(Movable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def main():
    var xs: List[S] = [S(1), S(2), S(3)]
    xs.swap_elements(0, 2)
    print(xs[0].v, xs[1].v, xs[2].v)
    print("end")
