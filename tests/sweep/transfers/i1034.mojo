@fieldwise_init
struct B(ImplicitlyCopyable):
    var n: Int
    def __bool__(self) -> Int:
        return self.n

def two(a: Int, c: Int):
    print(a, c)

def main():
    var xs: List[Int] = [10, 20]
    var b = B(-2)
    two(xs.unsafe_get(not b), xs.pop())
    print(len(xs))
