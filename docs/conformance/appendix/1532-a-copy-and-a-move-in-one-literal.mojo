@fieldwise_init
struct C(ImplicitlyCopyable):
    var n: Int


def main():
    var d = C(2)        # C is ImplicitlyCopyable
    var q: List[C] = [d, d^]
    print(len(q))
