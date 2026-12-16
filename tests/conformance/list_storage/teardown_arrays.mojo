def main():
    var xs: List[Array[Int, 2]] = [[1, 2], [3, 4]]
    xs^._unsafe_assume_destroyed_and_deallocate()
