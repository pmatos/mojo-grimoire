def main():
    var xs: List[List[Int]] = [[1]]
    xs.clear()
    xs^._unsafe_assume_destroyed_and_deallocate()
