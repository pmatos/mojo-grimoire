# A `List` passed `read` is used by location, so the binding is accepted.
def look(xs: List[Int]):
    ref c = xs
    print(len(c))


def main():
    look([1, 2])
