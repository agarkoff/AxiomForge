"""Ordinary-language binary search with four realistic bugs."""


def skip_equal(a, key):
    lo, hi = 0, len(a) - 1
    while lo <= hi:
        mid = (lo + hi) // 2
        if a[mid] <= key:
            lo = mid + 1
        elif a[mid] > key:
            hi = mid - 1
        else:
            return mid
    return -1


def out_of_bounds(a, key):
    lo, hi = 0, len(a)
    while lo <= hi:
        mid = (lo + hi) // 2
        if a[mid] < key:
            lo = mid + 1
        elif a[mid] > key:
            hi = mid - 1
        else:
            return mid
    return -1


def non_terminating(a, key, limit=100):
    lo, hi = 0, len(a) - 1
    steps = 0
    while lo <= hi:
        steps += 1
        if steps > limit:
            return "did not terminate within 100 steps"
        mid = (lo + hi) // 2
        if a[mid] < key:
            lo = mid
        elif a[mid] > key:
            hi = mid - 1
        else:
            return mid
    return -1


def unsorted_input(a, key):
    lo, hi = 0, len(a) - 1
    while lo <= hi:
        mid = (lo + hi) // 2
        if a[mid] < key:
            lo = mid + 1
        elif a[mid] > key:
            hi = mid - 1
        else:
            return mid
    return -1


if __name__ == "__main__":
    print("skip_equal([1,2,2,2,3], 2) =", skip_equal([1, 2, 2, 2, 3], 2))
    try:
        print("out_of_bounds([1,3], 5) =", out_of_bounds([1, 3], 5))
    except IndexError as exc:
        print("out_of_bounds([1,3], 5) raised IndexError:", exc)
    print("non_terminating([1,3], 5) =", non_terminating([1, 3], 5))
    print("unsorted_input([2,3,1], 1) =", unsorted_input([2, 3, 1], 1))
