# The list reserves the number of elements that the distance between the ends
# gives, which overflows, so the program aborts after `before` (#172, D-0008).
def main():
    print("before")
    print(List[Int](range(-1, 9223372036854775807, 9223372036854775807)))
