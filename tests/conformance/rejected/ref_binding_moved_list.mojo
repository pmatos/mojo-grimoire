@fieldwise_init
struct S(ImplicitlyCopyable):
    var id: Int

def take(var xs: List[S]):
    print("take")

def main():
    var xs: List[S] = [S(1)]
    take(xs^)
    ref r = xs[0]
    print("end")
