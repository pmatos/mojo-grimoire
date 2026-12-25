# As `list_distance_abort`, for a range of `Int8` with more elements than an
# `Int8` can count (#172, D-0008).
def main():
    print("before")
    print(len(List[Int8](range(Int8(-100), Int8(100)))))
